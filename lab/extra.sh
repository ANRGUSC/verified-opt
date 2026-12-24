python3 -m verified_opt controls
python3 -m venv .venv && .venv/bin/pip install -q pyelftools==0.33
PATH="$PWD/.venv/bin:$PATH" tools/rv2lean_agrees.sh
