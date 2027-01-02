import OMAReductions.R_oeis_a362001_R1_H2_R1

/-!
Robert Israel's A362001 (https://oeis.org/A362001), case k = 351.
Michael S. Branicky reported numerical verification through 10^6.
Statement by @jarrettbranch, reductions by @SebasBlackburn and @thread3d.

351² = 123201. Reading from the units position, the six digits
1, 0, 2, 3, 2, 1 occur at indices 5, 12, 13, 19, 33, 47 of 2^351.
-/

theorem OMA.solution : OMA.R_oeis_a362001_R1_H2_R1.H1 := by
  intro k _ hk
  subst k
  decide +kernel
