/-
  T330 piece 2292. found/Pnp2292 -- the quasi-polynomial clock as a computed map (M5 route (b), step 2).

  qpC c a n = (a + 1) * 2^((lgC n)^c) uses the logarithm lgC of Owf123 (lgC n = clog (n + 2)), which already has a
  computed unary form (Owf279.cf_lgU). pwP k is the polynomial x^k (pe_pwP). Every polynomial is below some qpC 2 a
  (pe_qpC, from n + 1 < 2^(lgC n) and Pnp310.pe_pow). The clock is computed: from a computed unary n, the unary
  qpC c a n is computed on every input whose length bounds 2^((lgC n)^c) by a polynomial (cf_qpC: lgC by cf_lgU, the
  power by cf_poly, 2^ by Pnp1020.cf_pow2, the factor a + 1 by cf_poly). In the padded diagonal language the input
  is padded to the clock length, so this length condition holds there.
    * pwP, pe_pwP, qpC, pe_qpC, cf_lgN, cf_powN, cf_qpC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2291
import found.Owf279
import found.Pnp1020

namespace Found.Pnp2292

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp310 (Ap Bp pe_pow)
open Found.Owf123 (lgC lgC_big)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf220 (IsU cf_poly)

/-- The polynomial x^k. -/
def pwP : Nat -> PE
  | 0 => .c 1
  | k + 1 => .mul (pwP k) .x

theorem pe_pwP (n : Nat) : forall k : Nat, pe (pwP k) n = n ^ k
  | 0 => rfl
  | k + 1 => by
    show pe (pwP k) n * n = n ^ (k + 1)
    rw [pe_pwP n k]
    rfl

/-- The quasi-polynomial clock (a + 1) * 2^((lgC n)^c). -/
def qpC (c a n : Nat) : Nat := (a + 1) * pow2 (lgC n ^ c)

theorem pe_qpC (e : PE) (n : Nat) : pe e n <= qpC 2 (pow2 (Ap e * Ap e + Bp e)) n := by
  have h0 : n <= pow2 (lgC n) := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ n) (lgC_big n))
  have h1 : pe e n <= pe e (pow2 (lgC n)) := pe_mono n _ h0 e
  have h2 := pe_pow (lgC n) e
  have h3 : Ap e * lgC n + Bp e <= (Ap e * Ap e + Bp e) + lgC n ^ 2 := by
    rw [Found.Pnp2291.sq_eq, Nat.add_right_comm]
    exact Nat.add_le_add_right (Found.Pnp2291.mul_le_split _ _) _
  have h4 := Found.Owf5.pow2_mono _ _ h3
  rw [Found.Owf5.pow2_add (Ap e * Ap e + Bp e) (lgC n ^ 2)] at h4
  show pe e n <= (pow2 (Ap e * Ap e + Bp e) + 1) * pow2 (lgC n ^ 2)
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h4
    (Nat.mul_le_mul_right _ (Nat.le_succ _))))

theorem cf_lgN (R : List Bool -> Prop) (nf : List Bool -> Nat) (cn : CompF R (fun z => tr (nf z))) : CompF R (fun z => tr (lgC (nf z))) :=
  cf_ext R _ _ (cf_comp R IsU (fun z => tr (nf z)) (fun u => tr (lgC u.length)) cn Found.Owf279.cf_lgU
      (fun z _ => Exists.intro (nf z) rfl))
    (fun z _ => by rw [tr_len])

theorem cf_powN (R : List Bool -> Prop) (nf : List Bool -> Nat) (cn : CompF R (fun z => tr (nf z))) (P : PE) : CompF R (fun z => tr (pe P (nf z))) :=
  cf_ext R _ _ (cf_comp R IsU (fun z => tr (nf z)) (fun u => tr (pe P u.length)) cn (cf_poly P)
      (fun z _ => Exists.intro (nf z) rfl))
    (fun z _ => by rw [tr_len])

theorem cf_qpC (R : List Bool -> Prop) (nf : List Bool -> Nat) (cn : CompF R (fun z => tr (nf z))) (c a : Nat) (B : PE) (hb : forall z, R z -> pow2 (lgC (nf z) ^ c) <= pe B z.length) :
    CompF R (fun z => tr (qpC c a (nf z))) := by
  have c1 := cf_lgN R nf cn
  have c2 : CompF R (fun z => tr (lgC (nf z) ^ c)) :=
    cf_ext R _ _ (cf_powN R (fun z => lgC (nf z)) c1 (pwP c)) (fun z _ => by rw [pe_pwP])
  have c3 := Found.Pnp1020.cf_pow2 R (fun z => lgC (nf z) ^ c) c2 B hb
  exact cf_powN R (fun z => pow2 (lgC (nf z) ^ c)) c3 (.mul (.c (a + 1)) .x)

end Found.Pnp2292

#print axioms Found.Pnp2292.pwP
#print axioms Found.Pnp2292.pe_pwP
#print axioms Found.Pnp2292.qpC
#print axioms Found.Pnp2292.pe_qpC
#print axioms Found.Pnp2292.cf_lgN
#print axioms Found.Pnp2292.cf_powN
#print axioms Found.Pnp2292.cf_qpC
