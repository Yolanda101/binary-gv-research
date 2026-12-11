PYTHON ?= python3
LEAN ?= lean
LATEXMK ?= latexmk
CXXFLAGS ?= -O2

.DEFAULT_GOAL := check
.PHONY: check spectrum projection simultaneous sphere-moments lean paper

check: spectrum projection simultaneous sphere-moments

spectrum:
	mkdir -p build
	$(PYTHON) -I -S GVWeightSpectrum.py > build/spectrum.txt
	diff -u expected.txt build/spectrum.txt

projection: build/projection_check
	build/projection_check

build/projection_check: projection_check.cpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) -std=c++20 -UNDEBUG $< -o $@

simultaneous:
	$(PYTHON) -I -S projection_optimality.py

lean:
	$(LEAN) BinaryGV.lean

paper:
	mkdir -p build/paper
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -outdir=build/paper 01-binary-gv/paper/Binary-GV-Research-Note.tex

sphere-moments:
	$(PYTHON) -I -S sphere_moment_check.py
