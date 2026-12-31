/-
  lib/acc/AccLindsey.lean — T46 shared library, P vs NP cell 5' (round 1576, route F1 step 6c). The two-player
  discrepancy bound for inner product mod 2 (Lindsey's lemma in Cauchy–Schwarz form), over any commutative ring with
  a positive cone. For phi, psi on {0,1}^n with phi^2 <= 1, all sums over allV n:
    (sum_u phi u * sum_v psi v * sgn (ipL u v))^2 <= 2^n * (2^n * sum_v psi v ^2)            (lindsey)
  With psi^2 <= 1 the right side is 2^(3n), so a rectangle phi(u) psi(v) has correlation at most 2^(-n/2) with
  (-1)^IP: the two-player case of the BNS bound. Proof: disc_step (AccDiscStep), sum exchange and delta_sum
  (AccSumDelta), ip_xor and ip_orth (AccIpOrth). len_congr replaces membership in allV n by a length condition.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSumDelta
namespace LibAccLindsey
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep LibAccDiscCS
open LibAccGipBias (sgn sgn_xor pre allV tk sL_app sL_pre cnt_allV)
open LibAccXorShift (xorV)
open LibAccIpOrth (ipL allZ lenN ip_orth ip_xor)
open LibAccSumDelta (sL_swap eqL allZ_xor delta_sum)

variable {R : Type} (K : CRing R)

/-- sums over allV n only see lists of length n. -/
theorem len_congr : ∀ (n : Nat) (f g : List Bool → R), (∀ v, lenN v = n → f v = g v) → sL K f (allV n) = sL K g (allV n)
  | 0, f, g, h => by
    show K.add (f []) K.zero = K.add (g []) K.zero
    rw [h [] rfl]
  | n + 1, f, g, h => by
    show sL K f (pre true (allV n) ++ pre false (allV n)) = sL K g (pre true (allV n) ++ pre false (allV n))
    rw [sL_app, sL_app, sL_pre, sL_pre, sL_pre, sL_pre,
      len_congr n (fun v => f (true :: v)) (fun v => g (true :: v)) (fun v hv => h (true :: v) (congrArg Nat.succ hv)),
      len_congr n (fun v => f (false :: v)) (fun v => g (false :: v)) (fun v hv => h (false :: v) (congrArg Nat.succ hv))]

theorem len_xor : ∀ v w : List Bool, lenN v = lenN w → lenN (xorV v w) = lenN v
  | [], w, h => by show lenN w = lenN []; exact h.symm
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | _ :: v, _ :: w, h => congrArg Nat.succ (len_xor v w (Nat.succ.inj h))

theorem cnt_sL {X : Type} : ∀ l : List X, cnt K l = sL K (fun _ => K.one) l
  | [] => rfl
  | _ :: l => by
    show K.add K.one (cnt K l) = K.add K.one (sL K (fun _ => K.one) l)
    rw [cnt_sL l]

/-- the inner sum over u collapses to the diagonal. -/
theorem inner_u (n : Nat) (psi : List Bool → R) (v w : List Bool) (hv : lenN v = n) (hw : lenN w = n) :
    sL K (fun u => K.mul (K.mul (psi v) (sgn K (ipL u v))) (K.mul (psi w) (sgn K (ipL u w)))) (allV n)
      = K.mul (K.mul (psi v) (psi w)) (cond (eqL v w) (tk K n) K.zero) := by
  have hl : lenN v = lenN w := hv.trans hw.symm
  rw [sL_congr K _ (fun u => K.mul (K.mul (psi v) (psi w)) (sgn K (ipL u (xorV v w)))) (fun u => by
    rw [ip_xor u v w hl, sgn_xor]; lib_ring) (allV n), ← mul_sL]
  have hx : lenN (xorV v w) = n := (len_xor v w hl).trans hv
  have ho := ip_orth K (xorV v w)
  rw [hx, allZ_xor v w hl] at ho
  rw [ho]

/-- **lindsey**: the two-player discrepancy bound for inner product mod 2. -/
theorem lindsey (P : Pos K) (n : Nat) (phi psi : List Bool → R)
    (hphi : ∀ u, P.nn (sub K K.one (K.mul (phi u) (phi u)))) :
    P.nn (sub K (K.mul (tk K n) (K.mul (tk K n) (sL K (fun v => K.mul (psi v) (psi v)) (allV n))))
      (K.mul (sL K (fun u => K.mul (phi u) (sL K (fun v => K.mul (psi v) (sgn K (ipL u v))) (allV n))) (allV n))
             (sL K (fun u => K.mul (phi u) (sL K (fun v => K.mul (psi v) (sgn K (ipL u v))) (allV n))) (allV n)))) := by
  have ds := disc_step K P phi hphi (fun u v => K.mul (psi v) (sgn K (ipL u v))) (allV n) (allV n)
  have eT : sL K (fun u => sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (sgn K (ipL u v))) (K.mul (psi w) (sgn K (ipL u w)))) (allV n)) (allV n)) (allV n)
      = K.mul (sL K (fun v => K.mul (psi v) (psi v)) (allV n)) (tk K n) := by
    rw [sL_swap K (fun u v => sL K (fun w => K.mul (K.mul (psi v) (sgn K (ipL u v))) (K.mul (psi w) (sgn K (ipL u w)))) (allV n)) (allV n) (allV n)]
    rw [sL_mul]
    apply len_congr K n
    intro v hv
    show sL K (fun u => sL K (fun w => K.mul (K.mul (psi v) (sgn K (ipL u v))) (K.mul (psi w) (sgn K (ipL u w)))) (allV n)) (allV n)
      = K.mul (K.mul (psi v) (psi v)) (tk K n)
    rw [sL_swap K (fun u w => K.mul (K.mul (psi v) (sgn K (ipL u v))) (K.mul (psi w) (sgn K (ipL u w)))) (allV n) (allV n)]
    rw [len_congr K n _ (fun w => K.mul (K.mul (psi v) (psi w)) (cond (eqL v w) (tk K n) K.zero)) (fun w hw => inner_u K n psi v w hv hw)]
    rw [sL_congr K _ (fun w => K.mul ((fun w => K.mul (psi v) (psi w)) w) (cond (eqL v w) (tk K n) K.zero)) (fun w => rfl) (allV n)]
    rw [delta_sum K (tk K n) n v (fun w => K.mul (psi v) (psi w)) hv]
  rw [eT, cnt_sL, cnt_allV] at ds
  have e : K.mul (tk K n) (K.mul (tk K n) (sL K (fun v => K.mul (psi v) (psi v)) (allV n)))
      = K.mul (tk K n) (K.mul (sL K (fun v => K.mul (psi v) (psi v)) (allV n)) (tk K n)) := by lib_ring
  rw [e]
  exact ds

end LibAccLindsey

#print axioms LibAccLindsey.len_congr
#print axioms LibAccLindsey.len_xor
#print axioms LibAccLindsey.cnt_sL
#print axioms LibAccLindsey.inner_u
#print axioms LibAccLindsey.lindsey
