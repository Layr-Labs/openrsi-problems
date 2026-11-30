.PHONY: check

check:
	uv run --locked python -m unittest discover -s tests

.PHONY: verify verify-doctor

verify:
	uv run --offline --locked python verify/problems.py $(if $(filter 1,$(PROVE)),--prove)

verify-doctor:
	uv run --offline --locked python verify/problems.py --doctor
