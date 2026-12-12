/-
  lang/CubicFive — T43, cycle 220: the cubic character of 5.

  p = 6n + 7, χ the cubic character of 𝔽_p, J = J(χ, χ) = a + bω, N(J) = a² − ab + b² = p. CubicRecip at the inert prime q = 5
  (k = 1) says χ(5) = J² p = J³ J̄ in 𝔽₅[ω]. Over 𝔽₅ (25 pairs (a, b)) J² (a² − ab + b²) = 1 iff b(2a − b) ≡ 0 (when
  a² − ab + b² ≢ 0), so with 4p = L² + 27M², L = 2a − b, b = 3M:
      5 is a cube mod p  ⇔  5 | b(2a − b)  ⇔  5 | LM:
    five_prime     5 is prime
    five_ne        5 ≠ 0 in 𝔽_p
    table5, table5'   the 25-case table over 𝔽₅ (both directions)
    cubic_five        χ(5) = 1 ⇒ 5 | b(2a − b)
    cubic_five_conv   5 | b(2a − b) ⇒ χ(5) = 1
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat; the table by rfl), no axioms.
-/
import lang.CubicTwo

namespace CubicFive

open FTAChain ZMod DetChain Frobenius CubicChar JacobiSum JacobiNorm CubicRecip LibGcd
open LibRing (castZ castN)

theorem ndv (m' q : Nat) (h : 5 = q * (m' + 1)) (hr : rem (m' + 1) 5 = 0 → False) : False :=
  hr (by rw [h, show q * (m' + 1) = q * (m' + 1) + 0 from rfl, rem_add_mul]; rfl)

theorem five_prime : ∀ d, Dv d (3 * 1 + 1 + 1) → d = 1 ∨ d = 3 * 1 + 1 + 1 := fun d hd =>
  match dv_le d 4 hd, hd with
  | ⟨k, hk⟩, ⟨q, hq⟩ => by
    match d with
    | 0 => exact absurd hq (fun e => Nat.noConfusion e)
    | 1 => exact Or.inl rfl
    | 2 => exact (ndv 1 q hq (fun e => Nat.noConfusion e)).elim
    | 3 => exact (ndv 2 q hq (fun e => Nat.noConfusion e)).elim
    | 4 => exact (ndv 3 q hq (fun e => Nat.noConfusion e)).elim
    | 5 => exact Or.inr rfl
    | d + 6 => exact absurd hk (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show d + 6 + k = d + k + 1 + 5 by lib_nat).symm.trans e)))))))

variable (n : Nat)

theorem five_ne : nsm (ring (6 * n + 5 + 1)) (3 * 1 + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero := fun e => by
  have h := congrArg Subtype.val e
  rw [nsm_one_val, md_small _ 5 (by rw [show 6 * n + 5 + 1 + 1 = 5 + (6 * n + 1) + 1 by lib_nat]; exact Nat.lt_succ_of_le (Nat.le_add_right 5 _))] at h
  exact Nat.noConfusion h

abbrev F5 := ring (3 * 1 + 1)
abbrev C5 := Cyclo3.cyc3 F5

def lhs (X Y : Zp (3 * 1 + 1)) : Zp (3 * 1 + 1) × Zp (3 * 1 + 1) :=
  C5.mul (pw C5 (X, Y) (1 + 1)) (pw C5 (F5.add (F5.add (F5.mul X X) (F5.neg (F5.mul X Y))) (F5.mul Y Y), F5.zero) 1)
def rhs (X Y : Zp (3 * 1 + 1)) : Zp (3 * 1 + 1) := F5.mul Y (F5.add (F5.add X X) (F5.neg Y))

def code (z : Zp (3 * 1 + 1) × Zp (3 * 1 + 1)) : Nat := z.1.val + 5 * z.2.val
def nrm (X Y : Zp (3 * 1 + 1)) : Zp (3 * 1 + 1) := F5.add (F5.add (F5.mul X X) (F5.neg (F5.mul X Y))) (F5.mul Y Y)
def chk (X Y : Zp (3 * 1 + 1)) : Bool := (!(Nat.beq (code (lhs X Y)) 1) || Nat.beq (rhs X Y).val 0) &&
  (!(Nat.beq (rhs X Y).val 0) || Nat.beq (nrm X Y).val 0 || Nat.beq (code (lhs X Y)) 1)

theorem chk_nat : ∀ x y : Nat, x < 5 → y < 5 → chk (mk (3 * 1 + 1) x) (mk (3 * 1 + 1) y) = true
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, 2, _, _ => rfl
  | 0, 3, _, _ => rfl
  | 0, 4, _, _ => rfl
  | 1, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 1, 2, _, _ => rfl
  | 1, 3, _, _ => rfl
  | 1, 4, _, _ => rfl
  | 2, 0, _, _ => rfl
  | 2, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | 2, 3, _, _ => rfl
  | 2, 4, _, _ => rfl
  | 3, 0, _, _ => rfl
  | 3, 1, _, _ => rfl
  | 3, 2, _, _ => rfl
  | 3, 3, _, _ => rfl
  | 3, 4, _, _ => rfl
  | 4, 0, _, _ => rfl
  | 4, 1, _, _ => rfl
  | 4, 2, _, _ => rfl
  | 4, 3, _, _ => rfl
  | 4, 4, _, _ => rfl
  | k + 5, _, h, _ => absurd h (fun e => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) e))
  | _, k + 5, _, h => absurd h (fun e => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) e))

theorem mk_val (X : Zp (3 * 1 + 1)) : X = mk (3 * 1 + 1) X.val := Subtype.ext (md_small _ _ X.2).symm

theorem chk_all (X Y : Zp (3 * 1 + 1)) : chk X Y = true := by
  rw [mk_val X, mk_val Y]; exact chk_nat X.val Y.val X.2 Y.2

theorem beq_self : ∀ m : Nat, Nat.beq m m = true
  | 0 => rfl
  | m + 1 => beq_self m

theorem beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem band_l : ∀ u v : Bool, (u && v) = true → u = true
  | true, _, _ => rfl
  | false, _, h => h
theorem band_r : ∀ u v : Bool, (u && v) = true → v = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

/-- **The table over 𝔽₅**: J² N(J) = 1 in 𝔽₅[ω] ⇒ b(2a − b) = 0. -/
theorem table5 (X Y : Zp (3 * 1 + 1)) (h : lhs X Y = C5.one) : rhs X Y = F5.zero := by
  have hc := band_l _ _ (chk_all X Y)
  rw [h] at hc
  have e : rhs X Y = ⟨0, Nat.zero_lt_succ _⟩ := Subtype.ext (beq_eq _ _ hc)
  exact e

/-- **and back**: b(2a − b) = 0, N(J) ≠ 0 ⇒ J² N(J) = 1 in 𝔽₅[ω]. -/
theorem table5' (X Y : Zp (3 * 1 + 1)) (h : rhs X Y = F5.zero) (hn : nrm X Y ≠ F5.zero) : lhs X Y = C5.one := by
  have hc := band_r _ _ (chk_all X Y)
  rw [h] at hc
  cases hb : Nat.beq (nrm X Y).val 0 with
  | true => exact absurd (Subtype.ext (beq_eq _ _ hb) : nrm X Y = F5.zero) hn
  | false =>
    rw [hb] at hc
    have e := beq_eq _ _ hc
    match hl : lhs X Y, e with
    | (u, v), e =>
      have e' : u.val + 5 * v.val = 1 := e
      have hv : v.val = 0 := by
        cases hv' : v.val with
        | zero => rfl
        | succ t => rw [hv', show 5 * (t + 1) = 5 * t + 4 + 1 by lib_nat, show u.val + (5 * t + 4 + 1) = u.val + 5 * t + 4 + 1 by lib_nat] at e'; exact Nat.noConfusion (Nat.succ.inj e')
      have hu : u.val = 1 := by rw [hv] at e'; exact e'
      exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)

theorem cast_norm (x y : Int) : castZ F5 (x * x - x * y + y * y) = F5.add (F5.add (F5.mul (castZ F5 x) (castZ F5 x)) (F5.neg (F5.mul (castZ F5 x) (castZ F5 y)))) (F5.mul (castZ F5 y) (castZ F5 y)) := by
  rw [show x * x - x * y + y * y = x * x + -(x * y) + y * y from rfl, IntCast.castZ_add, IntCast.castZ_add, HasseDavenport.castZ_neg,
    HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]

theorem cast_rhs (x y : Int) : castZ F5 (y * (x + x - y)) = rhs (castZ F5 x) (castZ F5 y) := by
  rw [show y * (x + x - y) = y * (x + x + -y) from rfl, HasseDavenport.castZ_mul, IntCast.castZ_add, IntCast.castZ_add, HasseDavenport.castZ_neg]; rfl

/-- **5 a cube mod p ⇒ 5 | b(2a − b)**, J = a + bω (4p = (2a − b)² + 3b²). -/
theorem cubic_five (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1))
    (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one)
    (h5 : chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * 1 + 1 + 1) (ring (6 * n + 5 + 1)).one) = (1, 0)) :
    IDv (Int.ofNat 5) ((J n w).2 * ((J n w).1 + (J n w).1 - (J n w).2)) := by
  have hc := cubic_recip_inert n 1 hpr five_prime w hw1 hw3 (five_ne n)
  rw [h5] at hc
  have hP : ph F5 (Pe n) = (F5.add (F5.add (F5.mul (castZ F5 (J n w).1) (castZ F5 (J n w).1)) (F5.neg (F5.mul (castZ F5 (J n w).1) (castZ F5 (J n w).2)))) (F5.mul (castZ F5 (J n w).2) (castZ F5 (J n w).2)), F5.zero) := by
    unfold Pe; rw [← jacobi_norm n hpr w hw1 hw3]; unfold ph; rw [cast_norm]; rfl
  rw [hP] at hc
  have hl : lhs (castZ F5 (J n w).1) (castZ F5 (J n w).2) = C5.one := hc.symm.trans (ph_one F5)
  exact CubicTwo.cast_zero_gen (3 * 1 + 1) _ ((cast_rhs _ _).trans (table5 _ _ hl))

theorem not_dv5 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (h : Dv (3 * 1 + 1 + 1) (6 * n + 5 + 1 + 1)) : False :=
  match hpr 5 h with
  | Or.inl e => Nat.noConfusion (Nat.succ.inj e)
  | Or.inr e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (e.trans (show 6 * n + 5 + 1 + 1 = 6 * n + 2 + 5 by lib_nat)))))))

theorem chi_cases (w x : Zp (6 * n + 5 + 1)) : chi3 n w x = (0, 0) ∨ chi3 n w x = (1, 0) ∨ chi3 n w x = (0, 1) ∨ chi3 n w x = (-1, -1) := by
  unfold chi3
  by_cases h1 : x = (ring (6 * n + 5 + 1)).zero
  · exact Or.inl (ite_t _ _ h1)
  · rw [ite_f _ _ h1]
    by_cases h2 : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = (ring (6 * n + 5 + 1)).one
    · exact Or.inr (Or.inl (ite_t _ _ h2))
    · rw [ite_f _ _ h2]
      by_cases h3 : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = w
      · exact Or.inr (Or.inr (Or.inl (ite_t _ _ h3)))
      · exact Or.inr (Or.inr (Or.inr (ite_f _ _ h3)))

/-- **5 | b(2a − b) ⇒ 5 is a cube mod p.** -/
theorem cubic_five_conv (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1))
    (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one)
    (hd : IDv (Int.ofNat 5) ((J n w).2 * ((J n w).1 + (J n w).1 - (J n w).2))) :
    chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * 1 + 1 + 1) (ring (6 * n + 5 + 1)).one) = (1, 0) := by
  have hc := cubic_recip_inert n 1 hpr five_prime w hw1 hw3 (five_ne n)
  have hP : ph F5 (Pe n) = (nrm (castZ F5 (J n w).1) (castZ F5 (J n w).2), F5.zero) := by
    unfold Pe; rw [← jacobi_norm n hpr w hw1 hw3]; unfold ph; rw [cast_norm]; rfl
  rw [hP] at hc
  have hr : rhs (castZ F5 (J n w).1) (castZ F5 (J n w).2) = F5.zero := by
    rw [← cast_rhs]
    match hd with
    | ⟨c, hc'⟩ => rw [hc', HasseDavenport.castZ_mul, show Int.ofNat 5 = Int.ofNat (3 + 1 + 1) from rfl, CubeAp.castP, zero_mul']
  have hn : nrm (castZ F5 (J n w).1) (castZ F5 (J n w).2) ≠ F5.zero := fun e => by
    have e1 : castZ F5 (Int.ofNat (6 * n + 5 + 1 + 1)) = F5.zero := by rw [← jacobi_norm n hpr w hw1 hw3, cast_norm]; exact e
    have e2 : mk (3 * 1 + 1) (6 * n + 5 + 1 + 1) = F5.zero := (IntCast.castN_mk _ _).symm.trans e1
    exact not_dv5 n hpr (md_zero_dv _ _ (congrArg Subtype.val e2))
  have h1 : ph F5 (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * 1 + 1 + 1) (ring (6 * n + 5 + 1)).one)) = C5.one := hc.trans (table5' _ _ hr hn)
  rcases chi_cases n w (nsm (ring (6 * n + 5 + 1)) (3 * 1 + 1 + 1) (ring (6 * n + 5 + 1)).one) with e | e | e | e
  · rw [e] at h1; exact absurd (congrArg (fun z => z.1.val) h1) (fun e' => Nat.noConfusion e')
  · exact e
  · rw [e] at h1; exact absurd (congrArg (fun z => z.1.val) h1) (fun e' => Nat.noConfusion e')
  · rw [e] at h1; exact absurd (congrArg (fun z => z.1.val) h1) (fun e' => Nat.noConfusion (Nat.succ.inj e'))

end CubicFive

#print axioms CubicFive.ndv
#print axioms CubicFive.five_prime
#print axioms CubicFive.five_ne
#print axioms CubicFive.chk_nat
#print axioms CubicFive.mk_val
#print axioms CubicFive.chk_all
#print axioms CubicFive.beq_self
#print axioms CubicFive.beq_eq
#print axioms CubicFive.band_l
#print axioms CubicFive.band_r
#print axioms CubicFive.table5
#print axioms CubicFive.table5'
#print axioms CubicFive.cast_norm
#print axioms CubicFive.cast_rhs
#print axioms CubicFive.cubic_five
#print axioms CubicFive.not_dv5
#print axioms CubicFive.chi_cases
#print axioms CubicFive.cubic_five_conv
