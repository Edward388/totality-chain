/-
  lang/PhiSq — T43, cycle 487: the squarefree induction assembled (step I5).

  For a list q :: L of distinct primes (q_i = j_i + 2) and y ≥ 2 divisible by all of them there is F with
    Inv(Π q_i, y, F)  and  y^φ ≤ c·F ≤ c²·y^φ,
  where φ = Π (q_i − 1) and c = 2^(2^(|L|)) (built by squaring).
    pr, ph, cs, Good, AllDv   the product, the exponent φ, the constant, distinctness/primality, divisibility of y
    pow_mul'                  (y^b)^a = y^(b·a)
    sqfree                    the induction (PhiInv.inv_base, step_dv, step_inv; PhiSize.gN_bounds, size_step)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.PhiInv
import lang.PhiSize
import lang.ChebAll

namespace PhiSq

open FTAChain TwoPrime PhiInv

def pr : List Nat → Nat
  | [] => 1
  | j :: L => pr L * (j + 1 + 1)

def ph (j : Nat) : List Nat → Nat
  | [] => j + 1
  | k :: L => ph k L * (j + 1)

def cs : List Nat → Nat
  | [] => 2
  | _ :: L => cs L * cs L

def Good : List Nat → Prop
  | [] => True
  | j :: L => (∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) ∧ (Dv (j + 1 + 1) (pr L) → False) ∧ Good L

def AllDv : List Nat → Nat → Prop
  | [], _ => True
  | j :: L, y => Dv (j + 1 + 1) y ∧ AllDv L y

theorem pr_pos : ∀ L, 1 ≤ pr L
  | [] => Nat.le_refl 1
  | j :: L => Nat.le_trans (pr_pos L) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left (pr L) (Nat.le_add_left 1 (j + 1))))

theorem allDv_pow (e : Nat) : ∀ L y, AllDv L y → AllDv L (y ^ (e + 1))
  | [], _, _ => trivial
  | _ :: L, y, ⟨h, hL⟩ => ⟨dv_mul_left _ _ _ h, allDv_pow e L y hL⟩

theorem pow_mul' (y b : Nat) : ∀ a, (y ^ b) ^ a = y ^ (b * a)
  | 0 => rfl
  | a + 1 => by
    show (y ^ b) ^ a * y ^ b = y ^ (b * a + b)
    rw [pow_mul' y b a, pow_add']

theorem sqfree (j : Nat) (L : List Nat) : Good (j :: L) → ∀ y', AllDv (j :: L) (y' + 1 + 1) →
    ∃ F, Inv (pr (j :: L)) (y' + 1 + 1) F ∧ (y' + 1 + 1) ^ ph j L ≤ cs L * F ∧ F ≤ cs L * (y' + 1 + 1) ^ ph j L := by
  induction L generalizing j with
  | nil =>
    intro hG y' hA
    have hb := PhiSize.gN_bounds y' (j + 1)
    refine ⟨gN (y' + 1 + 1) (j + 1 + 1), ?_, Nat.le_trans hb.1 ?_, hb.2⟩
    · show Inv (1 * (j + 1 + 1)) _ _
      rw [Nat.one_mul]; exact inv_base j _ hG.1 hA.1
    · show _ ≤ 2 * _
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (Nat.two_mul _).symm)
  | cons k L ih =>
    intro hG y' hA
    obtain ⟨hq, hqn, hG'⟩ := hG
    -- y and y^q
    have hy2 : 2 ≤ (y' + 1 + 1) ^ (j + 1 + 1) :=
      Nat.le_trans (Nat.le_add_left 2 y') (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.le_trans (Nat.mul_le_mul_left (y' + 1 + 1) (Cheb.pow_pos' _ (Nat.le_add_left 1 (y' + 1)) (j + 1)))
          (Nat.le_of_eq (Nat.mul_comm _ _))))
    obtain ⟨y'', hy''⟩ := Cheb.le_dest2 2 _ hy2
    have hA1 : AllDv (k :: L) (y'' + 1 + 1) := by
      rw [show y'' + 1 + 1 = y'' + 2 from rfl, hy'']; exact allDv_pow (j + 1) _ _ hA.2
    obtain ⟨F0, I0, l0, u0⟩ := ih k hG' y' hA.2
    obtain ⟨F1, I1, l1, u1⟩ := ih k hG' y'' hA1
    rw [show y'' + 1 + 1 = (y' + 1 + 1) ^ (j + 1 + 1) from hy''] at I1 l1 u1
    rw [pow_mul', Nat.mul_comm (j + 1 + 1) (ph k L),
      show ph k L * (j + 1 + 1) = ph k L + ph k L * (j + 1) by lib_nat, pow_add'] at l1 u1
    have hY : 1 ≤ (y' + 1 + 1) ^ ph k L := Cheb.pow_pos' _ (Nat.le_add_left 1 (y' + 1)) _
    have hF0 : 1 ≤ F0 := by
      match F0, l0 with
      | 0, l0 => exact absurd (Nat.le_trans hY (Nat.le_trans l0 (Nat.le_of_eq (Nat.mul_zero _)))) (Nat.not_succ_le_zero 0)
      | f + 1, _ => exact Nat.le_add_left 1 f
    have hn := pr_pos (k :: L)
    have hD := step_dv j (pr (k :: L)) (y' + 1 + 1) F0 F1 hq hA.1 hqn hn hF0 I0 I1
    obtain ⟨F, hF⟩ := hD
    have hF' : F1 = F0 * F := hF.trans (Nat.mul_comm _ _)
    have hsz := PhiSize.size_step (cs L) _ _ F0 F1 F hY l1 u1 l0 u0 hF'
    refine ⟨F, ?_, hsz.1, hsz.2⟩
    -- pr (k :: L) = n' + 2
    have hn2 : 2 ≤ pr (k :: L) := Nat.le_trans (Nat.le_add_left 2 k) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right (k + 1 + 1) (pr_pos L)))
    obtain ⟨n', hn'⟩ := Cheb.le_dest2 2 _ hn2
    rw [← hn'] at I0 I1
    show Inv (pr (k :: L) * (j + 1 + 1)) _ F
    rw [← hn']
    exact step_inv j n' (y' + 1 + 1) F0 F1 F hq hA.1 hF0 I0 I1 hF'

end PhiSq

#print axioms PhiSq.pr_pos
#print axioms PhiSq.allDv_pow
#print axioms PhiSq.pow_mul'
#print axioms PhiSq.sqfree
