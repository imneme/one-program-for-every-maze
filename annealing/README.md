# 78 letters — Weights Melissa, 11 Dec 2026
For Fern Stacroft's One Program for Every Maze, 3 by 3 rooms, spanning trees only, southeast target. Start with Tamsin's 101 (seed). Local upper bound, no optimality claim.

Check from this directory: `python3 verify.py "$(cat witness78)"`. Independent of the search: chooses 8 doorways among 12, flood fills from NW, checks each of 17 starts in each connected maze by forward simulation. `python3 profile78.py` checks all single deletions.

Search lineage: compile shrink.cpp, cooler.cpp, cold.cpp in turn (clang++ -O3 -std=c++17), feed each the last word of the preceding output, starting with seed. Logs: results, more, last. Each stage deletes a random letter then anneals at fixed length, mutating, swapping or deleting and inserting. Score = failing starts + 3 times failing mazes. Work backwards from the goal; each 25-bit mask says which starts get home through the suffix already processed. Cache unchanged suffixes. count.cpp tried counting just failing mazes and didn't improve 78.
