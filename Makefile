.PHONY: check

check:
	uv run --locked python -m unittest discover -s tests

.PHONY: verify verify-doctor verify-ecdsa

verify:
	uv run --offline --locked python script/verify_problems.py $(if $(filter 1,$(PROVE)),--prove)

verify-doctor:
	uv run --offline --locked python script/verify_problems.py --doctor

verify-ecdsa:
	uv run --offline --locked python script/verify_ecdsa.py
