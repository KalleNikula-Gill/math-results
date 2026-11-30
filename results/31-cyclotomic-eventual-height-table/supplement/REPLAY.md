From this folder, using any GCC-compatible C++17 compiler:

    g++ -O3 -std=c++17 arrange.cpp -o arrange
    g++ -O3 -std=c++17 reference.cpp -o reference
    ./arrange 13
    ./arrange 17
    ./arrange 19
    ./arrange 23
    ./reference
    python3 root_replay.py
    python3 witness_cutoffs.py

The first four commands after compilation reproduce WITNESSES-*.txt.
The reference enumerator reproduces REFERENCE-REPLAY.txt. The Python
script reproduces EXACT-PRIME-EXAMPLES.csv using only its standard library.
The last command reproduces SHARP-CUTOFFS.txt.
The reported tuple counts describe finite rational cells, not truncations
of the infinite prime parameters. PROOF.md explains this distinction.
