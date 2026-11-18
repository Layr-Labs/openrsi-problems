.PHONY: check

check:
	uv run --locked python -m unittest discover -s tests
