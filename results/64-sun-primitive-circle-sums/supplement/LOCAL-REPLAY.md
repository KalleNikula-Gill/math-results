# Independent certificate replay

Both C++17 finite-screen implementations were compiled independently and run through 50,000,000. Their output matched byte for byte with each other and with the supplied 2,515-row exception list. The largest listed prime was 14,804,791. All four certificate shards for exceptions above 500 reproduced the supplied digests exactly; every generated cycle was checked by the verifier for its full vertex traversal, all adjacent sums, and closure. This is a replay of the finite part, not a formalization of the analytic cutoff.
