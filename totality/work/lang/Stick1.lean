/-
  lang/Stick1 — T53, cycle 828 (Stickelberger divisibility, computational form, step 1):
  over 𝔽_p (p = J + 2 prime), **Σ_x (x(1 − x))^m = 0 whenever 1 ≤ m and 2m ≤ p − 2**:
  expand (1 − x)^m = ev(−x, 1, row m) (Frobenius.ev_row) and sum x^(m+i) term by term (HasseCM.ps_low).
  With m = t(p − 1)/ℓ this is J(χ^t, χ^t) ≡ 0 modulo the prime P_t = (p, ζ − r^t) for 2t < ℓ.
    sumK_negK, U, U_cons, U_nil, U_zero, len_row (with Frobenius.len_nxt), stick_zero
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.HasseCM
import lib.RingTac
import lib.Semi

namespace Stick1

open FTAChain ZMod YMChain Frobenius

theorem sumK_negK {R A : Type} (K : DetChain.CRing R) (f : A → R) : ∀ l : List A,
    sumK K (fun a => K.neg (f a)) l = K.neg (sumK K f l)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | a :: l => by
    show K.add (K.neg (f a)) (sumK K (fun a => K.neg (f a)) l) = K.neg (K.add (f a) (sumK K f l))
    rw [sumK_negK K f l]; lib_ring

theorem len_row : ∀ n, (row n).length = n + 1
  | 0 => rfl
  | n + 1 => (len_nxt 0 (row n)).trans (congrArg Nat.succ (len_row n))

variable (J : Nat)

/-- Σ_x x^e · ev(−x, 1, cs). -/
def U (e : Nat) (cs : List Nat) : Zp (J + 1) :=
  sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x e)
    (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one cs)) (CMInert.allZ (J + 1) (J + 1 + 1))

theorem U_cons (e c : Nat) (cs : List Nat) :
    U J e (c :: cs) = (ring (J + 1)).add
      ((ring (J + 1)).mul (nsm (ring (J + 1)) c (pw (ring (J + 1)) (ring (J + 1)).one cs.length)) (HasseCM.ps J e))
      ((ring (J + 1)).neg (U J (e + 1) cs)) := by
  have pt : ∀ x : Zp (J + 1), (ring (J + 1)).mul (pw (ring (J + 1)) x e)
      (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one (c :: cs)) =
      (ring (J + 1)).add ((ring (J + 1)).mul (nsm (ring (J + 1)) c (pw (ring (J + 1)) (ring (J + 1)).one cs.length)) (pw (ring (J + 1)) x e))
        ((ring (J + 1)).neg ((ring (J + 1)).mul (pw (ring (J + 1)) x (e + 1))
          (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one cs))) := fun x => by
    show (ring (J + 1)).mul (pw (ring (J + 1)) x e)
        ((ring (J + 1)).add (nsm (ring (J + 1)) c (pw (ring (J + 1)) (ring (J + 1)).one cs.length))
          ((ring (J + 1)).mul ((ring (J + 1)).neg x) (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one cs))) =
      (ring (J + 1)).add ((ring (J + 1)).mul (nsm (ring (J + 1)) c (pw (ring (J + 1)) (ring (J + 1)).one cs.length)) (pw (ring (J + 1)) x e))
        ((ring (J + 1)).neg ((ring (J + 1)).mul ((ring (J + 1)).mul (pw (ring (J + 1)) x e) x)
          (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one cs)))
    lib_ring
  show sumK (ring (J + 1)) _ _ = _
  rw [sumK_ext (ring (J + 1)) _ _ pt, sumK_add, ← mul_sumK, sumK_negK]
  rfl

theorem U_nil (e : Nat) : U J e [] = (ring (J + 1)).zero := by
  show sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x e) (ring (J + 1)).zero) _ = _
  rw [sumK_ext (ring (J + 1)) _ (fun _ => (ring (J + 1)).zero) (fun x => DetChain.mul_zero (ring (J + 1)) _), HasseCM.sumK_zero']

theorem U_zero : ∀ (cs : List Nat) (e : Nat), (∀ i, i < cs.length → HasseCM.ps J (e + i) = (ring (J + 1)).zero) →
    U J e cs = (ring (J + 1)).zero
  | [], e, _ => U_nil J e
  | c :: cs, e, h => by
    have h0 : HasseCM.ps J e = (ring (J + 1)).zero := h 0 (Nat.zero_lt_succ _)
    rw [U_cons, h0, U_zero cs (e + 1) (fun i hi => by
      rw [show e + 1 + i = e + (i + 1) by lib_nat]; exact h (i + 1) (Nat.succ_lt_succ hi))]
    lib_ring

/-- **Σ_x (x(1 − x))^m = 0 for 1 ≤ m, 2m ≤ p − 2.** -/
theorem stick_zero (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (m : Nat) (h1 : 1 ≤ m) (h2 : 2 * m ≤ J) :
    sumK (ring (J + 1)) (fun x => pw (ring (J + 1)) ((ring (J + 1)).mul x ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one)) m)
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero := by
  have pt : ∀ x : Zp (J + 1),
      pw (ring (J + 1)) ((ring (J + 1)).mul x ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one)) m =
      (ring (J + 1)).mul (pw (ring (J + 1)) x m) (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one (row m)) := fun x => by
    rw [pw_mul, ev_row]
  rw [sumK_ext (ring (J + 1)) _ _ pt]
  show U J m (row m) = _
  apply U_zero
  intro i hi
  rw [len_row] at hi
  exact HasseCM.ps_low J hpr (m + i) (Nat.le_trans h1 (Nat.le_add_right m i))
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hi) m) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) h2))

/-- **the Jacobi sum of the 𝔽_p-valued character ψ(x) = x^m vanishes**: Σ_x ψ(x)ψ(1 − x) = 0 for 1 ≤ m, 2m ≤ p − 2
    (with m = t(p − 1)/ℓ, ψ is χ^t reduced modulo P_t, so P_t divides J(χ^t, χ^t) when 2t < ℓ). -/
theorem jac_zero (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (m : Nat) (h1 : 1 ≤ m) (h2 : 2 * m ≤ J) :
    sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x m)
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) m))
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero := by
  rw [sumK_ext (ring (J + 1)) _ _ (fun x => (pw_mul (ring (J + 1)) x _ m).symm)]
  exact stick_zero J hpr m h1 h2

/-- **the general form**: Σ_x x^a (1 − x)^b = 0 for 1 ≤ a, a + b ≤ p − 2 (P_t | J(χ^a', χ^b') in computational form). -/
theorem jac_gen (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (a b : Nat) (h1 : 1 ≤ a) (h2 : a + b ≤ J) :
    sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x a)
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) b))
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero := by
  have pt : ∀ x : Zp (J + 1), (ring (J + 1)).mul (pw (ring (J + 1)) x a)
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) b) =
      (ring (J + 1)).mul (pw (ring (J + 1)) x a) (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one (row b)) := fun x => by
    rw [ev_row]
  rw [sumK_ext (ring (J + 1)) _ _ pt]
  show U J a (row b) = _
  apply U_zero
  intro i hi
  rw [len_row] at hi
  exact HasseCM.ps_low J hpr (a + i) (Nat.le_trans h1 (Nat.le_add_right a i))
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hi) a) h2)

end Stick1

#print axioms Stick1.sumK_negK
#print axioms Stick1.len_row
#print axioms Stick1.U_cons
#print axioms Stick1.U_nil
#print axioms Stick1.U_zero
#print axioms Stick1.stick_zero
#print axioms Stick1.jac_zero
#print axioms Stick1.jac_gen
