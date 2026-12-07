---- MODULE PublishedReleasesNeverChangeBytes ----
EXTENDS Naturals, FiniteSets

CONSTANTS PreparedLiveGuard, LegacyLiveGuard, PreparedStoreLock, LegacyDirectStoreLock,
          RetainDigestHistory, RetirementUsesLock

VARIABLES live, issued, pending, otherRetired, last

Target == <<"echo.42", "v3">>
Other == <<"other.problem", "v1">>
\* A digest stands for one signed manifest, which fixes the archive bytes.
Digests == {"A", "B"}
OtherRow == <<Other, "old">>
TargetRows == {Target} \X Digests
Writers == {"prepared", "legacy"}
Idle == [digest |-> "idle", snapshot |-> {}]
Outcome(event, writer) == [event |-> event, writer |-> writer]
Vars == <<live, issued, pending, otherRetired, last>>

TypeOK ==
    /\ live \subseteq TargetRows \cup {OtherRow}
    /\ issued \subseteq TargetRows
    /\ pending \in [Writers -> {Idle} \cup
         [digest : Digests, snapshot : SUBSET (TargetRows \cup {OtherRow})]]
    /\ otherRetired \in BOOLEAN
    /\ last \in [event : {"none", "live-conflict", "history-conflict", "same-digest-republish"},
                writer : Writers \cup {"none"}]

Init ==
    /\ live = {OtherRow}
    /\ issued = {}
    /\ pending = [w \in Writers |-> Idle]
    /\ otherRetired = FALSE
    /\ last = Outcome("none", "none")

\* problem_delivery.py:440-453 and publisher/publish.py:85-142 each hold .publish.lock
\* from the catalog read through its replacement.
\* problem_delivery.py:433-435 also checks before the package copy, only to fail fast.
\* That check changes nothing, so the model starts at the lock hold that writes.
UsesLock(w) == IF w = "prepared" THEN PreparedStoreLock ELSE LegacyDirectStoreLock

LockFree == \A w \in Writers : UsesLock(w) => pending[w] = Idle
CanCheck(w) == pending[w] = Idle /\ (UsesLock(w) => LockFree)
HasLiveGuard(w) == IF w = "prepared" THEN PreparedLiveGuard ELSE LegacyLiveGuard
LiveRejects(w) == HasLiveGuard(w) /\ live \cap TargetRows # {}
Conflicts(rows, d) == \E old \in Digests \ {d} : <<Target, old>> \in rows

\* Each writer checks the signed live rows. release_history.py:46-63 then checks every
\* row the store has published. history.json holds all of "issued": a writer saves its
\* row before the catalog lists it, and both writers and retirement save the live rows.
CheckLiveCatalog(w, d) ==
    /\ CanCheck(w)
    /\ ~LiveRejects(w)
    /\ ~(RetainDigestHistory /\ Conflicts(issued, d))
    /\ pending' = [pending EXCEPT ![w] = [digest |-> d, snapshot |-> live]]
    /\ UNCHANGED <<live, issued, otherRetired, last>>

RejectLiveConflict(w, d) ==
    /\ CanCheck(w)
    /\ LiveRejects(w)
    /\ Conflicts(live, d)
    /\ last' = Outcome("live-conflict", w)
    /\ UNCHANGED <<live, issued, pending, otherRetired>>

RejectHistoricalConflict(w, d) ==
    /\ CanCheck(w)
    /\ ~LiveRejects(w)
    /\ RetainDigestHistory
    /\ Conflicts(issued, d)
    /\ last' = Outcome("history-conflict", w)
    /\ UNCHANGED <<live, issued, pending, otherRetired>>

\* The archive is ready when the writer atomically replaces catalog.json using
\* its checked snapshot. "issued" records any mapping a consumer could retain.
WriteCatalog(w) ==
    /\ pending[w] # Idle
    /\ LET row == <<Target, pending[w].digest>>
       IN /\ live' = pending[w].snapshot \cup {row}
          /\ issued' = issued \cup {row}
          /\ last' = IF row \in issued /\ live \cap TargetRows = {}
                     THEN Outcome("same-digest-republish", w)
                     ELSE Outcome("none", "none")
    /\ pending' = [pending EXCEPT ![w] = Idle]
    /\ UNCHANGED otherRetired

\* release_history.py:71-85 removes one live row. history.json and the archive keep it.
RetireCatalogRow ==
    /\ RetirementUsesLock => LockFree
    /\ \E row \in live :
        /\ live' = live \ {row}
        /\ otherRetired' = (otherRetired \/ row = OtherRow)
    /\ UNCHANGED <<issued, pending, last>>

Next ==
    \/ \E w \in Writers, d \in Digests : CheckLiveCatalog(w, d)
    \/ \E w \in Writers, d \in Digests : RejectLiveConflict(w, d)
    \/ \E w \in Writers, d \in Digests : RejectHistoricalConflict(w, d)
    \/ \E w \in Writers : WriteCatalog(w)
    \/ RetireCatalogRow

Spec == Init /\ [][Next]_Vars
PublishedReleaseKeepsItsBytes == Cardinality(issued) <= 1
UnrelatedRetirementPersists == otherRetired => OtherRow \notin live

ReachNoPreparedLiveConflict == last # Outcome("live-conflict", "prepared")
ReachNoLegacyLiveConflict == last # Outcome("live-conflict", "legacy")
ReachNoRetiredTarget == issued = {} \/ live \cap TargetRows # {}
ReachNoPreparedHistoryConflict == last # Outcome("history-conflict", "prepared")
ReachNoLegacyHistoryConflict == last # Outcome("history-conflict", "legacy")
ReachNoSameDigestRepublish == last.event # "same-digest-republish"
ReachNoRetiredOther == ~otherRetired
=============================================================================
