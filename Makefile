# One program for every maze: check everything.
#   make test      quick tests (a few seconds; plain Python 3)
#   make check     the three universal programs against all 192 mazes; the proof's two facts; two mazes by turns (numpy)
#   make tables    rerun every row of the paper's table into results/ (the 4 x 4 row takes most of an hour)
#   make cloud     the lemma that failed, and its counterexample (a minute or two)
#   make paper     build paper/one-program.pdf (needs LaTeX)
#   make lean      check the Lean proofs (see lean/README.md)
PYTHON ?= python3

.PHONY: test check tables cloud paper lean

test:
	$(PYTHON) -m unittest discover -s tests

check:
	cd code && $(PYTHON) check_universal.py && $(PYTHON) check_universal.py 3 ../data/universal-3x3-short.txt \
	  && $(PYTHON) check_universal.py 3 ../data/universal-3x3-101.txt \
	  && $(PYTHON) check_universal.py 3 ../data/universal-3x3-78.txt \
	  && $(PYTHON) balance.py && $(PYTHON) two_mazes.py && $(PYTHON) derandomize.py mazes 2 && $(PYTHON) lower_bound.py
	cd annealing && $(PYTHON) verify.py "$$(cat witness78)" | grep -q '^78 0 failures of 3264 '

tables:
	cd code && { $(PYTHON) exhaustive.py mazes 2; $(PYTHON) exhaustive.py mazes 3; \
	  $(PYTHON) exhaustive.py bare 2; $(PYTHON) exhaustive.py bare 3; } > ../results/small.txt
	cd code && $(PYTHON) exhaustive.py loops 3 > ../results/loops-3.txt
	cd code && $(PYTHON) exhaustive.py bare 4 > ../results/bare-4.txt

cloud:
	cd code && $(PYTHON) cloud_lemma.py

paper:
	cd paper && latexmk -pdf one-program.tex

lean:
	cd lean && lake exe cache get && lake build && lake env lean Axioms.lean | diff - axioms-output.txt
