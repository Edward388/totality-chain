/-
  lib/acc/AccNWRecount.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: recounting the seeds of
  the explicit generator (q = n + 1, seed length N = q·q) as pairs (input y on the design set of pi, background z).
  The layout lay y z writes y on S_pi and keeps z elsewhere. Shifting z by the word eY y (y on S_pi, 0 elsewhere)
  gives lay (y ⊕ z|S_pi) z, and both shifts permute their cubes (cnt_shift), so for every test F
    Σ_{z ∈ cube N} #{y ∈ cube q : F (lay y z)} = 2^q · #{z ∈ cube N : F z}.
    bt_xor, len_xorW, len_gen, list_ext     bits of xor, lengths, list extensionality by bits
    dv_lt                                   t < q·q ⇒ dv q t < q
    eY, zS, lay, shift_lay                  xorW (eY y) z = lay (xorW y (zS z)) z  (|y| = q, |z| = N)
    recount                                 the identity above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWAvg

namespace LibAccNWRecount
open LibMod LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwShift LibAccEwUnion LibAccEwProb
open LibAccPrgHybStr LibAccPrgLink LibAccNWGen LibAccNWSeed

theorem bt_xor : ∀ (e z : List Bool) (t : Nat), e.length = z.length → bt t (xorW e z) = xor (bt t e) (bt t z)
  | [], [], 0, _ => rfl
  | [], [], _ + 1, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: e, _ :: z, t + 1, h => bt_xor e z t (Nat.succ.inj h)

theorem len_xorW : ∀ (e z : List Bool), e.length = z.length → (xorW e z).length = z.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: e, _ :: z, h => congrArg (· + 1) (len_xorW e z (Nat.succ.inj h))

theorem len_gen (g : Nat → Bool) : ∀ (N s : Nat), (genF g s N).length = N
  | 0, _ => rfl
  | N + 1, s => congrArg (· + 1) (len_gen g N (s + 1))

theorem list_ext : ∀ (a b : List Bool), a.length = b.length → (∀ t, t < a.length → bt t a = bt t b) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: a, y :: b, h, hb => by
    have h0 : x = y := hb 0 (Nat.succ_pos _)
    rw [h0, list_ext a b (Nat.succ.inj h) (fun t ht => hb (t + 1) (Nat.succ_lt_succ ht))]

variable (n : Nat)

theorem dv_lt (t : Nat) (ht : t < (n + 1) * (n + 1)) : dv (n + 1) t < n + 1 := by
  cases Nat.decLt (dv (n + 1) t) (n + 1) with
  | isTrue h => exact h
  | isFalse h =>
    have h1 : n + 1 ≤ dv (n + 1) t := Nat.ge_of_not_lt h
    have h2 : (n + 1) * (n + 1) ≤ t :=
      Nat.le_trans (Nat.mul_le_mul_left (n + 1) h1) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (spec (n + 1) t).symm))
    exact absurd ht (Nat.not_lt_of_le h2)

def eY (pi : List Nat) (y : List Bool) : List Bool := genF (fun t => seedF n pi y (fun _ => false) t) 0 ((n + 1) * (n + 1))
def zS (pi : List Nat) (z : List Bool) : List Bool := genF (fun x => bt (x * (n + 1) + evq (n + 1) pi x) z) 0 (n + 1)
def lay (pi : List Nat) (y z : List Bool) : List Bool := genF (fun t => seedF n pi y (fun t => bt t z) t) 0 ((n + 1) * (n + 1))

/-- **Shifting by the input word is the layout with a shifted input.** -/
theorem shift_lay (pi : List Nat) (y z : List Bool) (hy : y.length = n + 1) (hz : z.length = (n + 1) * (n + 1)) :
    xorW (eY n pi y) z = lay n pi (xorW y (zS n pi z)) z := by
  have hE : (eY n pi y).length = z.length := (len_gen _ _ 0).trans hz.symm
  have hZ : (zS n pi z).length = n + 1 := len_gen _ _ 0
  refine list_ext _ _ ?_ (fun t ht => ?_)
  · rw [len_xorW _ _ hE, hz]; exact (len_gen _ _ 0).symm
  · rw [len_xorW _ _ hE, hz] at ht
    rw [bt_xor _ _ t hE]
    show xor (bt t (genF _ 0 _)) (bt t z) = bt t (genF _ 0 _)
    rw [bt_gen _ _ 0 t ht, bt_gen _ _ 0 t ht, Nat.zero_add]
    unfold seedF
    cases hd : Nat.decEq (md (n + 1) t) (evq (n + 1) pi (dv (n + 1) t)) with
    | isTrue e =>
      show xor (bt (dv (n + 1) t) y) (bt t z) = bt (dv (n + 1) t) (xorW y (zS n pi z))
      have hdv := dv_lt n t ht
      rw [bt_xor y _ _ (hy.trans hZ.symm)]
      show _ = xor _ (bt (dv (n + 1) t) (genF _ 0 (n + 1)))
      rw [bt_gen _ _ 0 _ hdv, Nat.zero_add, ← e]
      have ht' : dv (n + 1) t * (n + 1) + md (n + 1) t = t :=
        (congrArg (· + md (n + 1) t) (Nat.mul_comm _ _)).trans (spec (n + 1) t).symm
      rw [ht']
    | isFalse _ => show xor false (bt t z) = bt t z; exact xor_false _

theorem len_zS (pi : List Nat) (z : List Bool) : (zS n pi z).length = n + 1 := len_gen _ _ 0

/-- **The recount.** -/
theorem recount (pi : List Nat) (F : List Bool → Bool) :
    sumS (fun z => cntT (fun y => F (lay n pi y z)) (cube (n + 1))) (cube ((n + 1) * (n + 1))) =
      2 ^ (n + 1) * cntT F (cube ((n + 1) * (n + 1))) := by
  have e1 : sumS (fun y => cntT (fun z => F (xorW (eY n pi y) z)) (cube ((n + 1) * (n + 1)))) (cube (n + 1)) =
      2 ^ (n + 1) * cntT F (cube ((n + 1) * (n + 1))) := by
    rw [← sum_const_cube]
    exact sum_congr_len (n + 1) _ _ (fun y _ => cnt_shift _ (eY n pi y) F (len_gen _ _ 0)) _ (LibAccEwAvg.all_cube _)
  rw [← e1]
  have e2 : sumS (fun y => cntT (fun z => F (xorW (eY n pi y) z)) (cube ((n + 1) * (n + 1)))) (cube (n + 1)) =
      sumS (fun y => sumS (fun z => bv (F (lay n pi (xorW y (zS n pi z)) z))) (cube ((n + 1) * (n + 1)))) (cube (n + 1)) := by
    refine sum_congr_len (n + 1) _ _ (fun y hy => ?_) _ (LibAccEwAvg.all_cube _)
    rw [cnt_bridge]
    exact sum_congr_len _ _ _ (fun z hz => by rw [shift_lay n pi y z hy hz]) _ (LibAccEwAvg.all_cube _)
  rw [e2, swap_sum]
  refine sum_congr_len _ _ _ (fun z _ => ?_) _ (LibAccEwAvg.all_cube _)
  rw [← cnt_shift (n + 1) (zS n pi z) (fun y => F (lay n pi y z)) (len_zS n pi z), cnt_bridge]
  refine sum_congr_len (n + 1) _ _ (fun y _ => ?_) _ (LibAccEwAvg.all_cube _)
  show bv (F (lay n pi (xorW (zS n pi z) y) z)) = bv (F (lay n pi (xorW y (zS n pi z)) z))
  rw [xor_comm]

end LibAccNWRecount

#print axioms LibAccNWRecount.bt_xor
#print axioms LibAccNWRecount.len_xorW
#print axioms LibAccNWRecount.len_gen
#print axioms LibAccNWRecount.list_ext
#print axioms LibAccNWRecount.dv_lt
#print axioms LibAccNWRecount.shift_lay
#print axioms LibAccNWRecount.len_zS
#print axioms LibAccNWRecount.recount
