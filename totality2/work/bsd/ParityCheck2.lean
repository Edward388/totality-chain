/-
  bsd/ParityCheck2.lean — T39 cycle 190: rank parity of the congruent-number curves, squarefree 801 ≤ n ≤ 1000.

  Lean 4 core, rfl. For E_n : y² = x³ − n²x the root number is −1 exactly for n ≡ 5, 6, 7 (mod 8)
  (classical; with TunnellMod8: A = B = 0 there). The computed analytic ranks of all 119 squarefree
  n in 801–1000 (NUMERIC_BSD_CONGRUENT5.jsonl) satisfy
      r odd  ⇔  n mod 8 ∈ {5, 6, 7}
  (parity conjecture, here as a check; ranks 0, 1, 2 occur: 50, 61, 8; with ParityCheck 605 of the 608 squarefree n ≤ 1000; the other three, 397–399, in Gap397).
    parity_ok     the check for every listed (n, r)
    count_ok      the list has 119 entries
-/
namespace ParityCheck2

def tbl : List (Nat × Nat) := [(802, 0), (803, 0), (805, 1), (806, 1), (807, 1), (809, 0), (811, 0), (813, 1), (814, 1), (815, 1), (817, 0), (818, 0), (821, 1), (822, 1), (823, 1), (826, 0), (827, 0), (829, 1), (830, 1), (831, 1), (834, 0), (835, 0), (838, 1), (839, 1), (842, 0), (843, 0), (849, 0), (851, 0), (853, 1), (854, 1), (857, 0), (858, 0), (859, 0), (861, 1), (862, 1), (863, 1), (865, 0), (866, 2), (869, 1), (870, 1), (871, 1), (874, 0), (877, 1), (878, 1), (879, 1), (881, 0), (883, 0), (885, 1), (886, 1), (887, 1), (889, 2), (890, 2), (893, 1), (894, 1), (895, 1), (897, 0), (898, 0), (899, 0), (901, 1), (902, 1), (903, 1), (905, 2), (906, 0), (907, 0), (910, 1), (911, 1), (913, 0), (914, 0), (915, 2), (917, 1), (919, 1), (921, 0), (922, 0), (923, 0), (926, 1), (929, 0), (930, 0), (933, 1), (934, 1), (935, 1), (937, 0), (938, 0), (939, 0), (941, 1), (942, 1), (943, 1), (946, 0), (947, 0), (949, 1), (951, 1), (953, 0), (955, 0), (957, 1), (958, 1), (959, 1), (962, 0), (965, 1), (966, 1), (967, 1), (969, 0), (970, 0), (971, 0), (973, 1), (974, 1), (977, 0), (978, 0), (979, 0), (982, 1), (983, 1), (985, 2), (986, 0), (987, 2), (989, 1), (991, 1), (993, 0), (994, 0), (995, 2), (997, 1), (998, 1)]

def odd8 (n : Nat) : Bool := Nat.beq (n % 8) 5 || Nat.beq (n % 8) 6 || Nat.beq (n % 8) 7

set_option maxRecDepth 100000 in
theorem parity_ok : tbl.all (fun (n, r) => Bool.beq (Nat.beq (r % 2) 1) (odd8 n)) = true := rfl
set_option maxRecDepth 100000 in
theorem count_ok : tbl.length = 119 := rfl

end ParityCheck2

#print axioms ParityCheck2.parity_ok
#print axioms ParityCheck2.count_ok
