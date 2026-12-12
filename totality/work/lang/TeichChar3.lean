/-
  lang/TeichChar3 — T54, cycle 829 (concrete ι₂, part 3 — the assembly): **the Jacobi sum of the Teichmüller character modulo p²
  is divisible by p exactly once** (p = j + 3 prime, M + 1 = p², ψ = ψ_e of TeichChar2, 1 ≤ e, 2e ≤ p − 2, and g ∈ 𝔽_p^× with
  g^e, g^(2e), g^(2e(p−2)) ≠ 1):
    J(ψ, ψ) = Σ_t ψ(t) ψ(1 − t) ∈ ℤ/p²:   red J = 0   and   J ≠ 0.
  Pieces: sum_one_allZ, red_P (p ≡ 0 mod p), unit_of (red a ≠ 0 ⇒ a cancels), psi_sum (Σψ_f = 0 by sum_scale), psi_sq, psi_iv,
  then CharSumGen.jac_norm (J J' = p), Stick1.jac_gen (red J = 0), StickVal.val_one.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TeichChar2
import lang.JacNormN
import lang.StickVal
import lang.Stick1
import lang.StickHom
import lib.RingTac
import lib.Semi

namespace TeichChar

open ZMod Frobenius YMChain

theorem sum_one_allZ {R : Type} (K : DetChain.CRing R) (m : Nat) :
    ∀ k, sumK K (fun _ : Zp m => K.one) (CMInert.allZ m k) = nsm K k K.one
  | 0 => rfl
  | k + 1 => by
    show sumK K (fun _ : Zp m => K.one) (CMInert.allZ m k ++ [mk m k]) = K.add (nsm K k K.one) K.one
    rw [sumK_append, sum_one_allZ K m k]
    show K.add (nsm K k K.one) (K.add K.one K.zero) = _
    lib_ring

variable (j M : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hM : M + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))

include hM in
theorem red_P : RedP2.red (j + 1) M (CharSumGen.Pp (ring M) j) = (ring (j + 1 + 1)).zero := by
  show RedP2.red (j + 1) M (sumK (ring M) (fun _ => (ring M).one) (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1))) = _
  rw [sum_one_allZ (ring M) (j + 1 + 1) (j + 1 + 1 + 1)]
  exact Subtype.ext (by
    show md (j + 1 + 1) ((nsm (ring M) (j + 1 + 1 + 1) (ring M).one).val) = 0
    rw [nsm_one_val, RedP2.mdmd (j + 1) M (j + 1 + 1 + 1) hM, md_self])

include hpr hM in
/-- an element whose reduction is nonzero cancels. -/
theorem unit_of (u : Zp M) (hu : RedP2.red (j + 1) M u ≠ (ring (j + 1 + 1)).zero) (a b : Zp M)
    (h : (ring M).mul a u = (ring M).mul b u) : a = b := by
  have hi := unit_p2 (j + 1) M hpr hM u hu
  calc a = (ring M).mul ((ring M).mul a u) (pw (ring M) u ((j + 1) * (j + 1 + 3) + 1)) := by rw [(ring M).mul_assoc, hi]; lib_ring
    _ = (ring M).mul ((ring M).mul b u) (pw (ring M) u ((j + 1) * (j + 1 + 3) + 1)) := by rw [h]
    _ = b := by rw [(ring M).mul_assoc, hi]; lib_ring

include hM in
theorem red_sub_one (a : Zp M) (h : RedP2.red (j + 1) M a ≠ (ring (j + 1 + 1)).one) :
    RedP2.red (j + 1) M ((ring M).add a ((ring M).neg (ring M).one)) ≠ (ring (j + 1 + 1)).zero := fun h0 => h (by
  rw [RedP2.red_add (j + 1) M (j + 1 + 1 + 1) hM, red_neg (j + 1) M hM, RedP2.red_one (j + 1) M (j + 1 + 1 + 1) hM] at h0
  calc RedP2.red (j + 1) M a = (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).add (RedP2.red (j + 1) M a) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (ring (j + 1 + 1)).one := by lib_ring
    _ = (ring (j + 1 + 1)).one := by rw [h0]; lib_ring)

include hpr hM in
/-- **Σ ψ_f = 0** when some g has g^f ≠ 1. -/
theorem psi_sum (f : Nat) (g : Zp (j + 1 + 1)) (hg : g ≠ (ring (j + 1 + 1)).zero) (hgf : pw (ring (j + 1 + 1)) g f ≠ (ring (j + 1 + 1)).one) :
    sumK (ring M) (psi (j + 1) M f) (CharSumGen.LL j) = (ring M).zero := by
  have hsc := CharSumGen.sum_scale (ring M) j hpr (psi (j + 1) M f) g hg
  have e1 : sumK (ring M) (fun x => psi (j + 1) M f ((ring (j + 1 + 1)).mul g x)) (CharSumGen.LL j) =
      (ring M).mul (psi (j + 1) M f g) (sumK (ring M) (psi (j + 1) M f) (CharSumGen.LL j)) := by
    rw [mul_sumK]
    exact sumK_ext (ring M) _ _ (fun x => psi_mul (j + 1) M hM f g x) _
  rw [e1] at hsc
  have hu : RedP2.red (j + 1) M ((ring M).add (psi (j + 1) M f g) ((ring M).neg (ring M).one)) ≠ (ring (j + 1 + 1)).zero :=
    red_sub_one j M hM _ (by rw [red_psi (j + 1) M hpr hM]; exact hgf)
  apply unit_of j M hpr hM _ hu
  calc (ring M).mul (sumK (ring M) (psi (j + 1) M f) (CharSumGen.LL j)) ((ring M).add (psi (j + 1) M f g) ((ring M).neg (ring M).one))
      = (ring M).add ((ring M).mul (psi (j + 1) M f g) (sumK (ring M) (psi (j + 1) M f) (CharSumGen.LL j)))
          ((ring M).neg (sumK (ring M) (psi (j + 1) M f) (CharSumGen.LL j))) := by lib_ring
    _ = (ring M).zero := by rw [hsc]; lib_ring
    _ = _ := by lib_ring

theorem psi_sq (e : Nat) (x : Zp (j + 1 + 1)) :
    (ring M).mul (psi (j + 1) M e x) (psi (j + 1) M e x) = psi (j + 1) M (e + e) x := by
  unfold psi
  rw [HasseCM.pw_add' (ring M) (pw (ring M) (lift (j + 1) M x) (j + 1 + 1 + 1)) e e]

include hM in
theorem psi_powk (e k : Nat) (x : Zp (j + 1 + 1)) :
    psi (j + 1) M e (pw (ring (j + 1 + 1)) x k) = psi (j + 1) M (e * k) x := by
  rw [psi_pw (j + 1) M hM]
  unfold psi
  rw [RootAll.pw_pw (ring M) (pw (ring M) (lift (j + 1) M x) (j + 1 + 1 + 1)) e k]

include hpr hM in
/-- **the Jacobi sum of the Teichmüller character ψ_(e+1) modulo p² is divisible by p exactly once**. -/
theorem jac_teich (e : Nat) (he2 : e + 1 + (e + 1) ≤ j + 1) (g : Zp (j + 1 + 1)) (hg : g ≠ (ring (j + 1 + 1)).zero)
    (hg1 : pw (ring (j + 1 + 1)) g (e + 1) ≠ (ring (j + 1 + 1)).one)
    (hg2 : pw (ring (j + 1 + 1)) g (e + 1 + (e + 1)) ≠ (ring (j + 1 + 1)).one)
    (hg3 : pw (ring (j + 1 + 1)) g ((e + 1 + (e + 1)) * (j + 1)) ≠ (ring (j + 1 + 1)).one) :
    RedP2.red (j + 1) M (CharSumGen.J2 (ring M) j (psi (j + 1) M (e + 1)) (psi (j + 1) M (e + 1))) = (ring (j + 1 + 1)).zero ∧
      CharSumGen.J2 (ring M) j (psi (j + 1) M (e + 1)) (psi (j + 1) M (e + 1)) ≠ (ring M).zero := by
  have hs := psi_sum j M hpr hM (e + 1) g hg hg1
  have hs2 : sumK (ring M) (fun a => (ring M).mul (psi (j + 1) M (e + 1) a) (psi (j + 1) M (e + 1) a)) (CharSumGen.LL j) = (ring M).zero := by
    rw [sumK_ext (ring M) _ _ (fun a => psi_sq j M (e + 1) a)]
    exact psi_sum j M hpr hM _ g hg hg2
  have hs2' : sumK (ring M) (fun a => (ring M).mul (psi (j + 1) M (e + 1) (CharSumGen.iv j a)) (psi (j + 1) M (e + 1) (CharSumGen.iv j a)))
      (CharSumGen.LL j) = (ring M).zero := by
    rw [sumK_ext (ring M) _ (fun a => psi (j + 1) M ((e + 1 + (e + 1)) * (j + 1)) a) (fun a => by
      rw [psi_sq j M (e + 1)]
      exact psi_powk j M hM (e + 1 + (e + 1)) (j + 1) a)]
    exact psi_sum j M hpr hM _ g hg hg3
  have hredP : RedP2.red (j + 1) M (CharSumGen.Pp (ring M) j) ≠ (ring (j + 1 + 1)).one := by
    rw [red_P j M hM]; exact fun h => PowerSum.one_ne_zero' (j + 1) h.symm
  have hcan : ∀ a b, (ring M).mul a ((ring M).add (CharSumGen.Pp (ring M) j) ((ring M).neg (ring M).one)) =
      (ring M).mul b ((ring M).add (CharSumGen.Pp (ring M) j) ((ring M).neg (ring M).one)) → a = b :=
    unit_of j M hpr hM _ (red_sub_one j M hM _ hredP)
  have hJJ := CharSumGen.jac_norm (ring M) j hpr (psi (j + 1) M (e + 1)) (psi_mul (j + 1) M hM (e + 1)) (psi_one (j + 1) M (e + 1))
    (psi_zero (j + 1) M e) hs hs2 hs2' hcan
  -- red J = 0
  have hdiv : RedP2.red (j + 1) M (CharSumGen.J2 (ring M) j (psi (j + 1) M (e + 1)) (psi (j + 1) M (e + 1))) = (ring (j + 1 + 1)).zero := by
    unfold CharSumGen.J2
    rw [StickHom.map_sumK (ring M) (ring (j + 1 + 1)) (RedP2.red (j + 1) M) (RedP2.red_add (j + 1) M (j + 1 + 1 + 1) hM)
      (RedP2.red_zero (j + 1) M (j + 1 + 1 + 1) hM)]
    rw [sumK_ext (ring (j + 1 + 1)) _ (fun x => (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x (e + 1))
      (pw (ring (j + 1 + 1)) ((ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one) (e + 1))) (fun x => by
        rw [RedP2.red_mul (j + 1) M (j + 1 + 1 + 1) hM, red_psi (j + 1) M hpr hM, red_psi (j + 1) M hpr hM,
          (ring (j + 1 + 1)).add_comm (ring (j + 1 + 1)).one])]
    exact Stick1.jac_gen (j + 1) hpr (e + 1) (e + 1) (Nat.succ_le_succ (Nat.zero_le e)) he2
  have hlt : j + 1 + 1 + 1 < M + 1 := by
    rw [hM]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 (j * (j + 5) + 5)) (j + 1 + 1 + 1))
      (Nat.le_of_eq (by lib_nat))
  have hP : CharSumGen.Pp (ring M) j ≠ (ring M).zero := by
    show sumK (ring M) (fun _ => (ring M).one) (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1)) ≠ _
    rw [sum_one_allZ (ring M) (j + 1 + 1) (j + 1 + 1 + 1)]
    exact StickVal.small_ne_zero M (j + 1 + 1) hlt
  exact StickVal.val_one (ring M) (ring M) (ring (j + 1 + 1)) (fun x => x) (RedP2.red (j + 1) M) (fun a b => rfl)
    (fun b => by lib_ring) _ _ _ hJJ hP hdiv

end TeichChar

#print axioms TeichChar.sum_one_allZ
#print axioms TeichChar.red_P
#print axioms TeichChar.unit_of
#print axioms TeichChar.red_sub_one
#print axioms TeichChar.psi_sum
#print axioms TeichChar.psi_sq
#print axioms TeichChar.psi_powk
#print axioms TeichChar.jac_teich
