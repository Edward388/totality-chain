/-
  lang/CubicSeven — T43, cycle 221: the cubic character of 7.

  p = 6(n + 1) + 7 (so p ≠ 7), χ the cubic character of 𝔽_p, J = J(χ, χ) = a + bω, N(J) = a² − ab + b² = p. CubicRecipSplit at the
  split prime q = 7 (m = 1) says χ̄(7) = (J p)² in 𝔽₇[ω]. Over 𝔽₇ (49 pairs (a, b)) (J N(J))² = 1 iff b(2a − b) ≡ 0 (when
  N(J) ≢ 0), so with 4p = L² + 27M², L = 2a − b, b = 3M:
      7 is a cube mod p  ⇔  7 | b(2a − b)  ⇔  7 | LM:
    seven_prime, seven_ne, not_dv7
    table7, table7'     the 49-case table over 𝔽₇ (both directions)
    cubic_seven         χ(7) = 1 ⇒ 7 | b(2a − b)
    cubic_seven_conv    7 | b(2a − b) ⇒ χ(7) = 1
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat; the table by rfl on closed terms), no axioms.
-/
import lang.CubicFive
import lang.CubicRecipSplit

namespace CubicSeven

open FTAChain ZMod DetChain Frobenius CubicChar JacobiSum JacobiNorm CubicRecip CubicRecipSplit LibGcd CubicFive
open LibRing (castZ castN)

theorem ndv7 (m' q : Nat) (h : 7 = q * (m' + 1)) (hr : rem (m' + 1) 7 = 0 → False) : False :=
  hr (by rw [h, show q * (m' + 1) = q * (m' + 1) + 0 from rfl, rem_add_mul]; rfl)

theorem seven_prime : ∀ d, Dv d (3 * 1 + 2 + 1 + 1) → d = 1 ∨ d = 3 * 1 + 2 + 1 + 1 := fun d hd =>
  match dv_le d 6 hd, hd with
  | ⟨k, hk⟩, ⟨q, hq⟩ => by
    match d with
    | 0 => exact absurd hq (fun e => Nat.noConfusion e)
    | 1 => exact Or.inl rfl
    | 2 => exact (ndv7 1 q hq (fun e => Nat.noConfusion e)).elim
    | 3 => exact (ndv7 2 q hq (fun e => Nat.noConfusion e)).elim
    | 4 => exact (ndv7 3 q hq (fun e => Nat.noConfusion e)).elim
    | 5 => exact (ndv7 4 q hq (fun e => Nat.noConfusion e)).elim
    | 6 => exact (ndv7 5 q hq (fun e => Nat.noConfusion e)).elim
    | 7 => exact Or.inr rfl
    | d + 8 => exact absurd hk (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show d + 8 + k = d + k + 1 + 7 by lib_nat).symm.trans e)))))))))

variable (n : Nat)

theorem seven_ne : nsm (ring (6 * (n + 1) + 5 + 1)) (3 * 1 + 2 + 1 + 1) (ring (6 * (n + 1) + 5 + 1)).one ≠ (ring (6 * (n + 1) + 5 + 1)).zero := fun e => by
  have h := congrArg Subtype.val e
  rw [nsm_one_val, md_small _ 7 (by rw [show 6 * (n + 1) + 5 + 1 + 1 = 7 + (6 * n + 5) + 1 by lib_nat]; exact Nat.lt_succ_of_le (Nat.le_add_right 7 _))] at h
  exact Nat.noConfusion h

theorem not_dv7 (hpr : ∀ d, Dv d (6 * (n + 1) + 5 + 1 + 1) → d = 1 ∨ d = 6 * (n + 1) + 5 + 1 + 1) (h : Dv (3 * 1 + 2 + 1 + 1) (6 * (n + 1) + 5 + 1 + 1)) : False :=
  match hpr 7 h with
  | Or.inl e => Nat.noConfusion (Nat.succ.inj e)
  | Or.inr e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (e.trans (show 6 * (n + 1) + 5 + 1 + 1 = 6 * n + 6 + 7 by lib_nat)))))))))

abbrev F7 := ring (3 * 1 + 2 + 1)
abbrev C7 := Cyclo3.cyc3 F7

def nrm (X Y : Zp (3 * 1 + 2 + 1)) : Zp (3 * 1 + 2 + 1) := F7.add (F7.add (F7.mul X X) (F7.neg (F7.mul X Y))) (F7.mul Y Y)
def lhs (X Y : Zp (3 * 1 + 2 + 1)) : Zp (3 * 1 + 2 + 1) × Zp (3 * 1 + 2 + 1) :=
  C7.mul (pw C7 (X, Y) (1 + 1)) (pw C7 (nrm X Y, F7.zero) (1 + 1))
def rhs (X Y : Zp (3 * 1 + 2 + 1)) : Zp (3 * 1 + 2 + 1) := F7.mul Y (F7.add (F7.add X X) (F7.neg Y))

def code (z : Zp (3 * 1 + 2 + 1) × Zp (3 * 1 + 2 + 1)) : Nat := z.1.val + 7 * z.2.val
def chk (X Y : Zp (3 * 1 + 2 + 1)) : Bool := (!(Nat.beq (code (lhs X Y)) 1) || Nat.beq (rhs X Y).val 0) &&
  (!(Nat.beq (rhs X Y).val 0) || Nat.beq (nrm X Y).val 0 || Nat.beq (code (lhs X Y)) 1)

theorem chk_nat : ∀ x y : Nat, x < 7 → y < 7 → chk (mk (3 * 1 + 2 + 1) x) (mk (3 * 1 + 2 + 1) y) = true
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, 2, _, _ => rfl
  | 0, 3, _, _ => rfl
  | 0, 4, _, _ => rfl
  | 0, 5, _, _ => rfl
  | 0, 6, _, _ => rfl
  | 1, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 1, 2, _, _ => rfl
  | 1, 3, _, _ => rfl
  | 1, 4, _, _ => rfl
  | 1, 5, _, _ => rfl
  | 1, 6, _, _ => rfl
  | 2, 0, _, _ => rfl
  | 2, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | 2, 3, _, _ => rfl
  | 2, 4, _, _ => rfl
  | 2, 5, _, _ => rfl
  | 2, 6, _, _ => rfl
  | 3, 0, _, _ => rfl
  | 3, 1, _, _ => rfl
  | 3, 2, _, _ => rfl
  | 3, 3, _, _ => rfl
  | 3, 4, _, _ => rfl
  | 3, 5, _, _ => rfl
  | 3, 6, _, _ => rfl
  | 4, 0, _, _ => rfl
  | 4, 1, _, _ => rfl
  | 4, 2, _, _ => rfl
  | 4, 3, _, _ => rfl
  | 4, 4, _, _ => rfl
  | 4, 5, _, _ => rfl
  | 4, 6, _, _ => rfl
  | 5, 0, _, _ => rfl
  | 5, 1, _, _ => rfl
  | 5, 2, _, _ => rfl
  | 5, 3, _, _ => rfl
  | 5, 4, _, _ => rfl
  | 5, 5, _, _ => rfl
  | 5, 6, _, _ => rfl
  | 6, 0, _, _ => rfl
  | 6, 1, _, _ => rfl
  | 6, 2, _, _ => rfl
  | 6, 3, _, _ => rfl
  | 6, 4, _, _ => rfl
  | 6, 5, _, _ => rfl
  | 6, 6, _, _ => rfl
  | k + 7, _, h, _ => absurd h (fun e => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 k) e))
  | _, k + 7, _, h => absurd h (fun e => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 k) e))
theorem chk_all (X Y : Zp (3 * 1 + 2 + 1)) : chk X Y = true := by
  rw [show X = mk (3 * 1 + 2 + 1) X.val from Subtype.ext (md_small _ _ X.2).symm, show Y = mk (3 * 1 + 2 + 1) Y.val from Subtype.ext (md_small _ _ Y.2).symm]
  exact chk_nat X.val Y.val X.2 Y.2

/-- **The table over 𝔽₇**: (J N(J))² = 1 in 𝔽₇[ω] ⇒ b(2a − b) = 0. -/
theorem table7 (X Y : Zp (3 * 1 + 2 + 1)) (h : lhs X Y = C7.one) : rhs X Y = F7.zero := by
  have hc := band_l _ _ (chk_all X Y)
  rw [h] at hc
  exact (Subtype.ext (beq_eq _ _ hc) : rhs X Y = ⟨0, Nat.zero_lt_succ _⟩)

/-- **and back**: b(2a − b) = 0, N(J) ≠ 0 ⇒ (J N(J))² = 1 in 𝔽₇[ω]. -/
theorem table7' (X Y : Zp (3 * 1 + 2 + 1)) (h : rhs X Y = F7.zero) (hn : nrm X Y ≠ F7.zero) : lhs X Y = C7.one := by
  have hc := band_r _ _ (chk_all X Y)
  rw [h] at hc
  cases hb : Nat.beq (nrm X Y).val 0 with
  | true => exact absurd (Subtype.ext (beq_eq _ _ hb) : nrm X Y = F7.zero) hn
  | false =>
    rw [hb] at hc
    have e := beq_eq _ _ hc
    match lhs X Y, e with
    | (u, v), e =>
      have e' : u.val + 7 * v.val = 1 := e
      have hv : v.val = 0 := by
        cases hv' : v.val with
        | zero => rfl
        | succ t => rw [hv', show 7 * (t + 1) = 7 * t + 6 + 1 by lib_nat, show u.val + (7 * t + 6 + 1) = u.val + 7 * t + 6 + 1 by lib_nat] at e'; exact Nat.noConfusion (Nat.succ.inj e')
      have hu : u.val = 1 := by rw [hv] at e'; exact e'
      exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)

theorem cast_norm (x y : Int) : castZ F7 (x * x - x * y + y * y) = nrm (castZ F7 x) (castZ F7 y) := by
  rw [show x * x - x * y + y * y = x * x + -(x * y) + y * y from rfl, IntCast.castZ_add, IntCast.castZ_add, HasseDavenport.castZ_neg,
    HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]; rfl

theorem cast_rhs (x y : Int) : castZ F7 (y * (x + x - y)) = rhs (castZ F7 x) (castZ F7 y) := by
  rw [show y * (x + x - y) = y * (x + x + -y) from rfl, HasseDavenport.castZ_mul, IntCast.castZ_add, IntCast.castZ_add, HasseDavenport.castZ_neg]; rfl

theorem hP (hpr : ∀ d, Dv d (6 * (n + 1) + 5 + 1 + 1) → d = 1 ∨ d = 6 * (n + 1) + 5 + 1 + 1) (w : Zp (6 * (n + 1) + 5 + 1))
    (hw1 : w ≠ (ring (6 * (n + 1) + 5 + 1)).one) (hw3 : pw (ring (6 * (n + 1) + 5 + 1)) w 3 = (ring (6 * (n + 1) + 5 + 1)).one) :
    ph F7 (Pe (n + 1)) = (nrm (castZ F7 (J (n + 1) w).1) (castZ F7 (J (n + 1) w).2), F7.zero) := by
  unfold Pe; rw [← jacobi_norm (n + 1) hpr w hw1 hw3]; unfold ph; rw [cast_norm]; rfl

/-- **7 a cube mod p ⇒ 7 | b(2a − b)**, J = a + bω (4p = (2a − b)² + 3b²). -/
theorem cubic_seven (hpr : ∀ d, Dv d (6 * (n + 1) + 5 + 1 + 1) → d = 1 ∨ d = 6 * (n + 1) + 5 + 1 + 1) (w : Zp (6 * (n + 1) + 5 + 1))
    (hw1 : w ≠ (ring (6 * (n + 1) + 5 + 1)).one) (hw3 : pw (ring (6 * (n + 1) + 5 + 1)) w 3 = (ring (6 * (n + 1) + 5 + 1)).one)
    (h7 : chi3 (n + 1) w (nsm (ring (6 * (n + 1) + 5 + 1)) (3 * 1 + 2 + 1 + 1) (ring (6 * (n + 1) + 5 + 1)).one) = (1, 0)) :
    IDv (Int.ofNat 7) ((J (n + 1) w).2 * ((J (n + 1) w).1 + (J (n + 1) w).1 - (J (n + 1) w).2)) := by
  have hc := cubic_recip_split (n + 1) 1 hpr seven_prime w hw1 hw3 (seven_ne n)
  unfold cb at hc
  rw [h7, hP n hpr w hw1 hw3] at hc
  have hl : lhs (castZ F7 (J (n + 1) w).1) (castZ F7 (J (n + 1) w).2) = C7.one := hc.symm.trans (ph_one F7)
  exact CubicTwo.cast_zero_gen (3 * 1 + 2 + 1) _ ((cast_rhs _ _).trans (table7 _ _ hl))

/-- **7 | b(2a − b) ⇒ 7 is a cube mod p.** -/
theorem cubic_seven_conv (hpr : ∀ d, Dv d (6 * (n + 1) + 5 + 1 + 1) → d = 1 ∨ d = 6 * (n + 1) + 5 + 1 + 1) (w : Zp (6 * (n + 1) + 5 + 1))
    (hw1 : w ≠ (ring (6 * (n + 1) + 5 + 1)).one) (hw3 : pw (ring (6 * (n + 1) + 5 + 1)) w 3 = (ring (6 * (n + 1) + 5 + 1)).one)
    (hd : IDv (Int.ofNat 7) ((J (n + 1) w).2 * ((J (n + 1) w).1 + (J (n + 1) w).1 - (J (n + 1) w).2))) :
    chi3 (n + 1) w (nsm (ring (6 * (n + 1) + 5 + 1)) (3 * 1 + 2 + 1 + 1) (ring (6 * (n + 1) + 5 + 1)).one) = (1, 0) := by
  have hc := cubic_recip_split (n + 1) 1 hpr seven_prime w hw1 hw3 (seven_ne n)
  rw [hP n hpr w hw1 hw3] at hc
  have hr : rhs (castZ F7 (J (n + 1) w).1) (castZ F7 (J (n + 1) w).2) = F7.zero := by
    rw [← cast_rhs]
    match hd with
    | ⟨c, hc'⟩ =>
      rw [hc', HasseDavenport.castZ_mul]
      have h0 : castZ F7 (Int.ofNat 7) = F7.zero := CubeAp.castP 5
      rw [h0, zero_mul']
  have hn : nrm (castZ F7 (J (n + 1) w).1) (castZ F7 (J (n + 1) w).2) ≠ F7.zero := fun e => by
    have e1 : castZ F7 (Int.ofNat (6 * (n + 1) + 5 + 1 + 1)) = F7.zero := by rw [← jacobi_norm (n + 1) hpr w hw1 hw3, cast_norm]; exact e
    have e2 : mk (3 * 1 + 2 + 1) (6 * (n + 1) + 5 + 1 + 1) = F7.zero := (IntCast.castN_mk _ _).symm.trans e1
    have hd7 : ∀ P : Nat, mk (3 * 1 + 2 + 1) P = F7.zero → Dv (3 * 1 + 2 + 1 + 1) P := fun P h => md_zero_dv (3 * 1 + 2 + 1) P (congrArg Subtype.val h)
    exact not_dv7 n hpr (hd7 _ e2)
  have h1 : ph F7 (cb (n + 1) w (nsm (ring (6 * (n + 1) + 5 + 1)) (3 * 1 + 2 + 1 + 1) (ring (6 * (n + 1) + 5 + 1)).one)) = C7.one := hc.trans (table7' _ _ hr hn)
  unfold cb at h1
  rcases chi_cases (n + 1) w (nsm (ring (6 * (n + 1) + 5 + 1)) (3 * 1 + 2 + 1 + 1) (ring (6 * (n + 1) + 5 + 1)).one) with e | e | e | e
  · rw [e] at h1; exact absurd (congrArg (fun z => z.1.val) h1) (fun e' => Nat.noConfusion e')
  · exact e
  · rw [e] at h1; exact absurd (congrArg (fun z => z.1.val) h1) (fun e' => Nat.noConfusion (Nat.succ.inj e'))
  · rw [e] at h1; exact absurd (congrArg (fun z => z.1.val) h1) (fun e' => Nat.noConfusion e')

end CubicSeven

#print axioms CubicSeven.ndv7
#print axioms CubicSeven.seven_prime
#print axioms CubicSeven.seven_ne
#print axioms CubicSeven.not_dv7
#print axioms CubicSeven.chk_nat
#print axioms CubicSeven.chk_all
#print axioms CubicSeven.table7
#print axioms CubicSeven.table7'
#print axioms CubicSeven.cast_norm
#print axioms CubicSeven.cast_rhs
#print axioms CubicSeven.hP
#print axioms CubicSeven.cubic_seven
#print axioms CubicSeven.cubic_seven_conv
