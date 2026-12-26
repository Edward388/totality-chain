/-
  lib/acc/AccFE2.lean — T46 shared library, P vs NP cell 5' (round 879, ladder FE). **One-input step of the
  exponential-sum bound, in integers.** For integer functions A, B on digit lists and the shift S = shK 1 w (powers
  shK k w, S^6 = identity on lists of digits below 6), write Phi = A + i B. Then |Phi + i S Phi|^2 summed over Z_6^r
  is at most 15/4 of |Phi|^2 summed (fe_step: 4 E' <= 15 E). Exact identity (fe_ident): 21 (15 E - 4 E') =
  3 sum (7 B - 4 K A)^2 + 3 sum A^2 + 16 sum (A + S^2 A + S^4 A)^2 with K A = A o S - A o S^5 (round 877 certificate;
  15/4 > 2 + sqrt 3, the largest value of |1 + w^k i|^2). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFE1
namespace LibAccFE2
set_option autoImplicit false
open LibMod (md)
open LibAccFE1 (s6 sumV hd0 tl0 shL s6_congr sumV_shift sumV_congr sumV_add sumV_smul sumV_nonneg nn2 six_pos)

/-- All digits below 6. -/
def dg6 : List Nat → Bool
  | [] => true
  | u :: v => Nat.blt u 6 && dg6 v

/-- k w, digitwise mod 6. -/
def mulL (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: w => md 6 (k * a) :: mulL k w

/-- Shift by k w. -/
def shK (k : Nat) (w v : List Nat) : List Nat := shL (mulL k w) v

theorem hd_mul (k : Nat) : ∀ w, hd0 (mulL k w) = md 6 (k * hd0 w)
  | [] => rfl
  | _ :: _ => rfl

theorem tl_mul (k : Nat) : ∀ w, tl0 (mulL k w) = mulL k (tl0 w)
  | [] => rfl
  | _ :: _ => rfl

theorem md_comp (u a b : Nat) : md 6 (md 6 (u + a) + b) = md 6 (u + (a + b)) := by
  rw [LibMod.md_add six_pos (md 6 (u + a)) b, LibMod.md_md six_pos, ← LibMod.md_add six_pos (u + a) b, Nat.add_assoc]

theorem md_kk (j k a : Nat) : md 6 (md 6 (k * a) + md 6 (j * a)) = md 6 ((j + k) * a) := by
  rw [← LibMod.md_add six_pos (k * a) (j * a)]
  have e : k * a + j * a = (j + k) * a := by lib_nat
  rw [e]

theorem shK_comp (j k : Nat) : ∀ (w v : List Nat), shK j w (shK k w v) = shK (j + k) w v
  | _, [] => rfl
  | w, u :: v => by
    show md 6 (md 6 (u + hd0 (mulL k w)) + hd0 (mulL j w)) :: shL (tl0 (mulL j w)) (shL (tl0 (mulL k w)) v)
      = md 6 (u + hd0 (mulL (j + k) w)) :: shL (tl0 (mulL (j + k) w)) v
    rw [tl_mul j w, tl_mul k w, tl_mul (j + k) w]
    have ih := shK_comp j k (tl0 w) v
    unfold shK at ih
    rw [ih, md_comp, hd_mul, hd_mul, hd_mul]
    rw [LibMod.md_add six_pos u (md 6 (k * hd0 w) + md 6 (j * hd0 w)), md_kk, ← LibMod.md_add six_pos u]
    rw [LibMod.md_add six_pos u (md 6 ((j + k) * hd0 w)), LibMod.md_md six_pos, ← LibMod.md_add six_pos u]

theorem six_dvd (a : Nat) : md 6 (6 * a) = 0 := by
  have h := LibMod.md_add_mul six_pos 0 a
  rw [Nat.zero_add] at h
  exact h

theorem lt6_of (u : Nat) (h : Nat.blt u 6 = true) : u < 6 := Nat.le_of_ble_eq_true h

theorem shK_six : ∀ (w v : List Nat), dg6 v = true → shK 6 w v = v
  | _, [], _ => rfl
  | w, u :: v, h => by
    show md 6 (u + hd0 (mulL 6 w)) :: shL (tl0 (mulL 6 w)) v = u :: v
    have hu : Nat.blt u 6 = true := by
      cases e : Nat.blt u 6 with
      | true => rfl
      | false => rw [show dg6 (u :: v) = (Nat.blt u 6 && dg6 v) from rfl, e] at h; exact Bool.noConfusion h
    have hv : dg6 v = true := by
      rw [show dg6 (u :: v) = (Nat.blt u 6 && dg6 v) from rfl, hu] at h; exact h
    rw [tl_mul, hd_mul, six_dvd, Nat.add_zero, LibMod.md_of_lt six_pos (lt6_of u hu)]
    have ih := shK_six (tl0 w) v hv
    unfold shK at ih
    rw [ih]

theorem sumV_congr6 : ∀ (r : Nat) (f g : List Nat → Int), (∀ v, dg6 v = true → f v = g v) → sumV r f = sumV r g
  | 0, _, _, e => e [] rfl
  | r + 1, f, g, e => by
    have q : ∀ u, u < 6 → sumV r (fun v => f (u :: v)) = sumV r (fun v => g (u :: v)) := fun u hu =>
      sumV_congr6 r _ _ (fun v hv => e (u :: v) (by
        show (Nat.blt u 6 && dg6 v) = true
        rw [hv, show Nat.blt u 6 = true from Nat.le_of_lt_succ (Nat.succ_lt_succ hu) |> Nat.ble_eq_true_of_le]; rfl))
    show s6 (fun u => sumV r (fun v => f (u :: v))) = s6 (fun u => sumV r (fun v => g (u :: v)))
    dsimp only [s6]
    rw [q 0 (by decide), q 1 (by decide), q 2 (by decide), q 3 (by decide), q 4 (by decide), q 5 (by decide)]

theorem sumV_shK (r k : Nat) (w : List Nat) (f : List Nat → Int) : sumV r (fun v => f (shK k w v)) = sumV r f :=
  sumV_shift r (mulL k w) f

/-- S^j (S^k v) = v when j + k = 6, on digit lists. -/
theorem shK_back (j k : Nat) (hjk : j + k = 6) (w v : List Nat) (hv : dg6 v = true) : shK j w (shK k w v) = v := by
  rw [shK_comp, hjk, shK_six w v hv]

theorem lin3 (r : Nat) (c1 c2 c3 : Int) (f1 f2 f3 : List Nat → Int) :
    sumV r (fun v => c1 * f1 v + c2 * f2 v + c3 * f3 v) = c1 * sumV r f1 + c2 * sumV r f2 + c3 * sumV r f3 := by
  rw [sumV_add r (fun v => c1 * f1 v + c2 * f2 v) (fun v => c3 * f3 v), sumV_add r (fun v => c1 * f1 v) (fun v => c2 * f2 v),
    sumV_smul r c1 f1, sumV_smul r c2 f2, sumV_smul r c3 f3]

theorem lin6 (r : Nat) (c1 c2 c3 c4 c5 c6 : Int) (f1 f2 f3 f4 f5 f6 : List Nat → Int) :
    sumV r (fun v => c1 * f1 v + c2 * f2 v + c3 * f3 v + (c4 * f4 v + c5 * f5 v + c6 * f6 v)) =
      c1 * sumV r f1 + c2 * sumV r f2 + c3 * sumV r f3 + (c4 * sumV r f4 + c5 * sumV r f5 + c6 * sumV r f6) := by
  rw [sumV_add r (fun v => c1 * f1 v + c2 * f2 v + c3 * f3 v) (fun v => c4 * f4 v + c5 * f5 v + c6 * f6 v), lin3, lin3]

theorem le0_of_nn {x : Int} (h : Int.NonNeg x) : 0 ≤ x := by
  show Int.NonNeg (x - 0); rw [show x - 0 = x by lib_int]; exact h

theorem nn_of_le0 {x : Int} (h : 0 ≤ x) : Int.NonNeg x := by
  have h' : Int.NonNeg (x - 0) := h
  rw [show x - 0 = x by lib_int] at h'; exact h'

theorem sq_nn : ∀ x : Int, 0 ≤ x * x
  | Int.ofNat n => le0_of_nn (Int.NonNeg.mk (n * n))
  | Int.negSucc n => le0_of_nn (Int.NonNeg.mk ((n + 1) * (n + 1)))

theorem nn_of_21 : ∀ x : Int, Int.NonNeg (21 * x) → Int.NonNeg x
  | Int.ofNat n, _ => Int.NonNeg.mk n
  | Int.negSucc m, h => by
    have h' : Int.NonNeg (Int.negSucc (21 * m + 20)) := h
    nomatch h'

section
variable (r : Nat) (w : List Nat) (A B : List Nat → Int)

theorem sq_shift (k : Nat) (F : List Nat → Int) :
    sumV r (fun v => F (shK k w v) * F (shK k w v)) = sumV r (fun v => F v * F v) :=
  sumV_shK r k w (fun x => F x * F x)

theorem cross15 : sumV r (fun v => A v * B (shK 1 w v)) = sumV r (fun v => B v * A (shK 5 w v)) := by
  refine Eq.trans (sumV_shK r 5 w (fun x => A x * B (shK 1 w x))).symm ?_
  apply sumV_congr6; intro v hv
  show A (shK 5 w v) * B (shK 1 w (shK 5 w v)) = B v * A (shK 5 w v)
  rw [shK_back 1 5 rfl w v hv]; lib_int

theorem p15 : sumV r (fun v => A (shK 1 w v) * A (shK 5 w v)) = sumV r (fun v => A v * A (shK 4 w v)) := by
  refine Eq.trans (sumV_shK r 5 w (fun x => A (shK 1 w x) * A (shK 5 w x))).symm ?_
  apply sumV_congr6; intro v hv
  show A (shK 1 w (shK 5 w v)) * A (shK 5 w (shK 5 w v)) = A v * A (shK 4 w v)
  rw [shK_back 1 5 rfl w v hv, shK_comp 5 5, show 5 + 5 = 4 + 6 from rfl, ← shK_comp 4 6, shK_six w v hv]

theorem p02 : sumV r (fun v => A v * A (shK 2 w v)) = sumV r (fun v => A v * A (shK 4 w v)) := by
  refine Eq.trans (sumV_shK r 4 w (fun x => A x * A (shK 2 w x))).symm ?_
  apply sumV_congr6; intro v hv
  show A (shK 4 w v) * A (shK 2 w (shK 4 w v)) = A v * A (shK 4 w v)
  rw [shK_back 2 4 rfl w v hv]; lib_int

theorem p24 : sumV r (fun v => A (shK 2 w v) * A (shK 4 w v)) = sumV r (fun v => A v * A (shK 4 w v)) := by
  refine Eq.trans (sumV_shK r 2 w (fun x => A (shK 2 w x) * A (shK 4 w x))).symm ?_
  apply sumV_congr6; intro v hv
  show A (shK 2 w (shK 2 w v)) * A (shK 4 w (shK 2 w v)) = A v * A (shK 4 w v)
  rw [shK_back 4 2 rfl w v hv, shK_comp 2 2, show 2 + 2 = 4 from rfl]; lib_int

/-- The summed |Phi + i S Phi|^2. -/
def Ep : Int := sumV r (fun v => (A v - B (shK 1 w v)) * (A v - B (shK 1 w v)) + (B v + A (shK 1 w v)) * (B v + A (shK 1 w v)))

/-- The summed |Phi|^2. -/
def En : Int := sumV r (fun v => A v * A v + B v * B v)

/-- **The exact certificate.** -/
theorem fe_ident : 21 * (15 * En r A B - 4 * Ep r w A B) =
    3 * sumV r (fun v => (7 * B v - 4 * (A (shK 1 w v) - A (shK 5 w v))) * (7 * B v - 4 * (A (shK 1 w v) - A (shK 5 w v))))
    + 3 * sumV r (fun v => A v * A v)
    + 16 * sumV r (fun v => (A v + A (shK 2 w v) + A (shK 4 w v)) * (A v + A (shK 2 w v) + A (shK 4 w v))) := by
  have hE : Ep r w A B = 1 * sumV r (fun v => A v * A v) + 1 * sumV r (fun v => B (shK 1 w v) * B (shK 1 w v))
      + 1 * sumV r (fun v => B v * B v) + (1 * sumV r (fun v => A (shK 1 w v) * A (shK 1 w v))
      + 2 * sumV r (fun v => B v * A (shK 1 w v)) + (-2) * sumV r (fun v => A v * B (shK 1 w v))) := by
    rw [← lin6]; unfold Ep; apply sumV_congr; intro v; lib_int
  have hN : En r A B = 1 * sumV r (fun v => A v * A v) + 1 * sumV r (fun v => B v * B v) + 0 * sumV r (fun _ => 0) := by
    rw [← lin3]; unfold En; apply sumV_congr; intro v; lib_int
  have hS : sumV r (fun v => (7 * B v - 4 * (A (shK 1 w v) - A (shK 5 w v))) * (7 * B v - 4 * (A (shK 1 w v) - A (shK 5 w v))))
      = 49 * sumV r (fun v => B v * B v) + (-56) * sumV r (fun v => B v * A (shK 1 w v)) + 56 * sumV r (fun v => B v * A (shK 5 w v))
      + (16 * sumV r (fun v => A (shK 1 w v) * A (shK 1 w v)) + 16 * sumV r (fun v => A (shK 5 w v) * A (shK 5 w v))
      + (-32) * sumV r (fun v => A (shK 1 w v) * A (shK 5 w v))) := by
    rw [← lin6]; apply sumV_congr; intro v; lib_int
  have hQ : sumV r (fun v => (A v + A (shK 2 w v) + A (shK 4 w v)) * (A v + A (shK 2 w v) + A (shK 4 w v)))
      = 1 * sumV r (fun v => A v * A v) + 1 * sumV r (fun v => A (shK 2 w v) * A (shK 2 w v)) + 1 * sumV r (fun v => A (shK 4 w v) * A (shK 4 w v))
      + (2 * sumV r (fun v => A v * A (shK 2 w v)) + 2 * sumV r (fun v => A v * A (shK 4 w v))
      + 2 * sumV r (fun v => A (shK 2 w v) * A (shK 4 w v))) := by
    rw [← lin6]; apply sumV_congr; intro v; lib_int
  rw [hE, hN, hS, hQ, sq_shift r w 1 B, sq_shift r w 1 A, sq_shift r w 5 A, sq_shift r w 2 A, sq_shift r w 4 A,
    cross15 r w A B, p15 r w A, p02 r w A, p24 r w A]
  lib_int

/-- **One-input step: 4 E' <= 15 E.** -/
theorem fe_step : 4 * Ep r w A B ≤ 15 * En r A B := by
  show Int.NonNeg (15 * En r A B - 4 * Ep r w A B)
  apply nn_of_21
  rw [fe_ident]
  have h1 := sumV_nonneg r _ (fun v => sq_nn (7 * B v - 4 * (A (shK 1 w v) - A (shK 5 w v))))
  have h2 := sumV_nonneg r _ (fun v => sq_nn (A v))
  have h3 := sumV_nonneg r _ (fun v => sq_nn (A v + A (shK 2 w v) + A (shK 4 w v)))
  generalize sumV r (fun v => (7 * B v - 4 * (A (shK 1 w v) - A (shK 5 w v))) * (7 * B v - 4 * (A (shK 1 w v) - A (shK 5 w v)))) = X at h1 ⊢
  generalize sumV r (fun v => A v * A v) = Y at h2 ⊢
  generalize sumV r (fun v => (A v + A (shK 2 w v) + A (shK 4 w v)) * (A v + A (shK 2 w v) + A (shK 4 w v))) = Z at h3 ⊢
  have a := nn_of_le0 h1; have b := nn_of_le0 h2; have c := nn_of_le0 h3
  cases a with | mk x => cases b with | mk y => cases c with | mk z =>
  exact Int.NonNeg.mk (3 * x + 3 * y + 16 * z)

end

end LibAccFE2

#print axioms LibAccFE2.dg6
#print axioms LibAccFE2.mulL
#print axioms LibAccFE2.shK
#print axioms LibAccFE2.hd_mul
#print axioms LibAccFE2.tl_mul
#print axioms LibAccFE2.md_comp
#print axioms LibAccFE2.md_kk
#print axioms LibAccFE2.shK_comp
#print axioms LibAccFE2.six_dvd
#print axioms LibAccFE2.lt6_of
#print axioms LibAccFE2.shK_six
#print axioms LibAccFE2.sumV_congr6
#print axioms LibAccFE2.sumV_shK
#print axioms LibAccFE2.shK_back
#print axioms LibAccFE2.lin3
#print axioms LibAccFE2.lin6
#print axioms LibAccFE2.le0_of_nn
#print axioms LibAccFE2.nn_of_le0
#print axioms LibAccFE2.sq_nn
#print axioms LibAccFE2.nn_of_21
#print axioms LibAccFE2.sq_shift
#print axioms LibAccFE2.cross15
#print axioms LibAccFE2.p15
#print axioms LibAccFE2.p02
#print axioms LibAccFE2.p24
#print axioms LibAccFE2.Ep
#print axioms LibAccFE2.En
#print axioms LibAccFE2.fe_ident
#print axioms LibAccFE2.fe_step
