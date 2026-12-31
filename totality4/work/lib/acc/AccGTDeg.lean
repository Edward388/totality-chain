/-
  lib/acc/AccGTDeg.lean — T46 shared library, P vs NP cell 5' (round 1650, MixLB route (g3), step 1): the
  degree-decreasing identity of Grolmusz–Tardos Lemma 3.9 (SIAM J. Comput. 29 (2000), p. 1217), in a form where
  every new modulus-m argument is linear in the Boolean b. For any h : residues -> Bool, any Q, R and b in {0,1},
  and alpha with alpha m = 1 + P q:
    [h((b Q + R) mod m)] = alpha Σ_{j<m} [h((R + j b) mod m)] + alpha Σ_{j<m} [h((Q + R + j (1 + (m-1) b)) mod m)]
                           - alpha #h - P q [h((b Q + R) mod m)]
  (deg_dec), where #h = Σ_{c<m} [h c]. It rests on sum_cyc (the residues y + j, j < m, run over all residues once)
  and sum_zero (y + j m has the residue of y). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTLayer

namespace LibAccGTDeg
open LibMod LibAccGTClust LibAccGTPowZ LibAccGTLayer

/-- Σ_{j<m} f((y + j) mod m) = Σ_{c<m} f c. -/
theorem sum_cyc (m : Nat) (hm : 0 < m) (f : Nat → Int) : ∀ y, sumZ (fun j => f (md m (y + j))) m = sumZ f m
  | 0 => sumZ_congr _ _ m (fun j hj => by
      rw [Nat.zero_add]
      exact congrArg f (md_unique (n := m) (q := 0) hj (by rw [Nat.mul_zero, Nat.zero_add])).1)
  | y + 1 => by
    rw [← sum_cyc m hm f y]
    obtain ⟨m', hm'⟩ := LibAccGTExp.ex_pred m hm
    subst hm'
    rw [sumZ_front (fun j => f (md (m' + 1) (y + j))) m']
    show sumZ (fun j => f (md (m' + 1) (y + 1 + j))) m' + f (md (m' + 1) (y + 1 + m')) =
      f (md (m' + 1) y) + sumZ (fun e => f (md (m' + 1) (y + (e + 1)))) m'
    have e1 : md (m' + 1) (y + 1 + m') = md (m' + 1) y := by
      rw [show y + 1 + m' = y + (m' + 1) * 1 by rw [Nat.mul_one, Nat.add_assoc, Nat.add_comm 1 m'],
        md_add_mul (Nat.succ_pos m')]
    have e2 : sumZ (fun j => f (md (m' + 1) (y + 1 + j))) m' = sumZ (fun e => f (md (m' + 1) (y + (e + 1)))) m' :=
      sumZ_congr _ _ m' (fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j])
    rw [e1, e2]
    generalize sumZ (fun e => f (md (m' + 1) (y + (e + 1)))) m' = A
    generalize f (md (m' + 1) y) = B
    lib_int

/-- Σ_{j<m} f((y + j m) mod m) = m f(y mod m). -/
theorem sum_zero (m : Nat) (hm : 0 < m) (f : Nat → Int) (y : Nat) :
    ∀ M, sumZ (fun j => f (md m (y + j * m))) M = (M : Int) * f (md m y)
  | 0 => (show (0 : Int) = 0 * f (md m y) by lib_int)
  | M + 1 => by
    show sumZ (fun j => f (md m (y + j * m))) M + f (md m (y + M * m)) = ((M + 1 : Nat) : Int) * f (md m y)
    rw [sum_zero m hm f y M, Nat.mul_comm M m, md_add_mul hm]
    show (M : Int) * f (md m y) + f (md m y) = ((M : Int) + 1) * f (md m y)
    generalize f (md m y) = A
    generalize (M : Int) = B
    lib_int

/-- the number of accepting residues. -/
def cntA (m : Nat) (h : Nat → Bool) : Int := sumZ (fun c => ((bv (h c) : Nat) : Int)) m

/-- **degree decreasing** (Grolmusz–Tardos Lemma 3.9, linear in b). -/
theorem deg_dec (m : Nat) (hm : 0 < m) (P α q : Nat) (hα : α * m = 1 + P * q) (h : Nat → Bool) (b : Bool)
    (Q R : Nat) :
    ((bv (h (md m (bv b * Q + R))) : Nat) : Int) =
      (α : Int) * sumZ (fun j => ((bv (h (md m (R + j * bv b))) : Nat) : Int)) m +
      (α : Int) * sumZ (fun j => ((bv (h (md m (Q + R + j * (1 + (m - 1) * bv b)))) : Nat) : Int)) m -
      (α : Int) * cntA m h - (P : Int) * ((q * bv (h (md m (bv b * Q + R))) : Nat) : Int) := by
  have hαZ : (α : Int) * (m : Int) = 1 + (P : Int) * (q : Int) := by
    show ((α * m : Nat) : Int) = ((1 + P * q : Nat) : Int)
    rw [hα]
  cases b with
  | false =>
    show ((bv (h (md m (0 * Q + R))) : Nat) : Int) =
      (α : Int) * sumZ (fun j => ((bv (h (md m (R + j * 0))) : Nat) : Int)) m +
      (α : Int) * sumZ (fun j => ((bv (h (md m (Q + R + j * (1 + (m - 1) * 0)))) : Nat) : Int)) m -
      (α : Int) * cntA m h - (P : Int) * ((q * bv (h (md m (0 * Q + R))) : Nat) : Int)
    have e1 : sumZ (fun j => ((bv (h (md m (R + j * 0))) : Nat) : Int)) m = (m : Int) * ((bv (h (md m R)) : Nat) : Int) := by
      rw [← sum_zero m hm (fun c => ((bv (h c) : Nat) : Int)) R m]
      exact sumZ_congr _ _ m (fun j _ => by
        show ((bv (h (md m (R + j * 0))) : Nat) : Int) = ((bv (h (md m (R + j * m))) : Nat) : Int)
        rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm j m, md_add_mul hm])
    have e2 : sumZ (fun j => ((bv (h (md m (Q + R + j * (1 + (m - 1) * 0)))) : Nat) : Int)) m = cntA m h := by
      unfold cntA
      rw [← sum_cyc m hm (fun c => ((bv (h c) : Nat) : Int)) (Q + R)]
      exact sumZ_congr _ _ m (fun j _ => by
        show ((bv (h (md m (Q + R + j * (1 + (m - 1) * 0)))) : Nat) : Int) = ((bv (h (md m (Q + R + j))) : Nat) : Int)
        rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one])
    rw [e1, e2, Nat.zero_mul, Nat.zero_add]
    show ((bv (h (md m R)) : Nat) : Int) = (α : Int) * ((m : Int) * ((bv (h (md m R)) : Nat) : Int)) + (α : Int) * cntA m h -
      (α : Int) * cntA m h - (P : Int) * ((q : Int) * ((bv (h (md m R)) : Nat) : Int))
    have e3 : (α : Int) * ((m : Int) * ((bv (h (md m R)) : Nat) : Int)) =
        ((α : Int) * (m : Int)) * ((bv (h (md m R)) : Nat) : Int) := by
      generalize (α : Int) = A
      generalize (m : Int) = B
      generalize ((bv (h (md m R)) : Nat) : Int) = C
      lib_int
    rw [e3, hαZ]
    generalize ((bv (h (md m R)) : Nat) : Int) = C
    generalize (α : Int) = A
    generalize cntA m h = D
    generalize (P : Int) = E
    generalize (q : Int) = F
    lib_int
  | true =>
    show ((bv (h (md m (1 * Q + R))) : Nat) : Int) =
      (α : Int) * sumZ (fun j => ((bv (h (md m (R + j * 1))) : Nat) : Int)) m +
      (α : Int) * sumZ (fun j => ((bv (h (md m (Q + R + j * (1 + (m - 1) * 1)))) : Nat) : Int)) m -
      (α : Int) * cntA m h - (P : Int) * ((q * bv (h (md m (1 * Q + R))) : Nat) : Int)
    have e1 : sumZ (fun j => ((bv (h (md m (R + j * 1))) : Nat) : Int)) m = cntA m h := by
      unfold cntA
      rw [← sum_cyc m hm (fun c => ((bv (h c) : Nat) : Int)) R]
      exact sumZ_congr _ _ m (fun j _ => by
        show ((bv (h (md m (R + j * 1))) : Nat) : Int) = ((bv (h (md m (R + j))) : Nat) : Int)
        rw [Nat.mul_one])
    have hm1 : 1 + (m - 1) * 1 = m := by
      obtain ⟨m', hm'⟩ := LibAccGTExp.ex_pred m hm
      subst hm'
      show 1 + m' * 1 = m' + 1
      rw [Nat.mul_one, Nat.add_comm]
    have e2 : sumZ (fun j => ((bv (h (md m (Q + R + j * (1 + (m - 1) * 1)))) : Nat) : Int)) m =
        (m : Int) * ((bv (h (md m (Q + R))) : Nat) : Int) := by
      rw [← sum_zero m hm (fun c => ((bv (h c) : Nat) : Int)) (Q + R) m]
      exact sumZ_congr _ _ m (fun j _ => by
        show ((bv (h (md m (Q + R + j * (1 + (m - 1) * 1)))) : Nat) : Int) = ((bv (h (md m (Q + R + j * m))) : Nat) : Int)
        rw [hm1])
    rw [e1, e2, Nat.one_mul]
    show ((bv (h (md m (Q + R))) : Nat) : Int) = (α : Int) * cntA m h + (α : Int) * ((m : Int) * ((bv (h (md m (Q + R))) : Nat) : Int)) -
      (α : Int) * cntA m h - (P : Int) * ((q : Int) * ((bv (h (md m (Q + R))) : Nat) : Int))
    have e3 : (α : Int) * ((m : Int) * ((bv (h (md m (Q + R))) : Nat) : Int)) =
        ((α : Int) * (m : Int)) * ((bv (h (md m (Q + R))) : Nat) : Int) := by
      generalize (α : Int) = A
      generalize (m : Int) = B
      generalize ((bv (h (md m (Q + R))) : Nat) : Int) = C
      lib_int
    rw [e3, hαZ]
    generalize ((bv (h (md m (Q + R))) : Nat) : Int) = C
    generalize (α : Int) = A
    generalize cntA m h = D
    generalize (P : Int) = E
    generalize (q : Int) = F
    lib_int

end LibAccGTDeg

#print axioms LibAccGTDeg.sum_cyc
#print axioms LibAccGTDeg.sum_zero
#print axioms LibAccGTDeg.deg_dec
