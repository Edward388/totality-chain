/-
  ym/GapVolE — T45C-g2 step 2: one volume step for every gauge group with a Haar integral given on codes
  (ym/HaarE), the code-indexed form of ym/WilsonVolStep.  For the weights w_i = c0 + f_i of ym/GapHE with certified
  w_i ≥ m > 0 and a plaquette y whose weight is far from the observable U_p:
    pw_nn, pw_ne   m^k ≥ 0, m^k ≠ 0
    z_pos          Z_1(M) ≥ m^{|M|} > 0                                    (ProdSOSE.cert_prodC_ge)
    ew_ge          ⟨w_y⟩_M ≥ m                                             (certified (w_y − m) Π w)
    half_bnd       −B ≤ c + c ≤ B, 0 ≤ h, h + h = 1  ⇒  −hB ≤ c ≤ hB
    vol_step_E     |⟨U_p⟩_{M ∪ {y}} − ⟨U_p⟩_M| ≤ (h B) κ,  B the clustering constant of GapHE.gap_HE for (U_p, w_y)
  (Lad5E.vol_stepE + GapHE.gap_HE + OField.cov_bound).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Lad5E
import ym.GapHE
import lib.RingTac

namespace GapVolE

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG OField

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_nn (a : R) (ha : O.le K.zero a) (h1 : O.le K.zero K.one) : ∀ k, O.le K.zero (pwR K a k)
  | 0 => h1
  | k + 1 => O.mul_nonneg _ _ (pw_nn a ha h1 k) ha

theorem pw_ne (a : R) (ha : O.le K.zero a) (hne : a ≠ K.zero) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) :
    ∀ k, pwR K a k ≠ K.zero
  | 0 => h10
  | k + 1 => fun e => hne (O.pos_mul_eq_zero _ _ (pw_nn K O a ha h1 k) (pw_ne a ha hne h1 h10 k) e)

theorem half_bnd (h B c : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (hc : O.le (K.neg B) (K.add c c) ∧ O.le (K.add c c) B) :
    O.le (K.neg (K.mul h B)) c ∧ O.le c (K.mul h B) := by
  have ec : K.mul h (K.add c c) = c := by
    have e : K.mul h (K.add c c) = K.mul (K.add h h) c := by lib_ring
    rw [e, hh, K.one_mul]
  have u := O.mul_le_mul_right _ _ h hc.2 h0
  have l := O.mul_le_mul_right _ _ h hc.1 h0
  rw [K.mul_comm (K.add c c) h, ec, K.mul_comm B h] at u
  rw [K.mul_comm (K.add c c) h, ec, K.mul_comm (K.neg B) h, YMChain.mul_neg_r K h B] at l
  exact ⟨l, u⟩

theorem hB_nn (h B c : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (hc : O.le (K.neg B) (K.add c c) ∧ O.le (K.add c c) B) : O.le K.zero (K.mul h B) := by
  have a := O.add_le_add _ _ _ _ (O.le_trans _ _ _ hc.1 hc.2) (O.le_refl B)
  have e0 : K.add (K.neg B) B = K.zero := by rw [K.add_comm]; exact K.add_neg B
  rw [e0] at a
  have b := O.mul_nonneg _ _ h0 a
  have e1 : K.mul h (K.add B B) = B := by
    have e : K.mul h (K.add B B) = K.mul (K.add h h) B := by lib_ring
    rw [e, hh, K.one_mul]
  rw [e1] at b
  exact O.mul_nonneg _ _ h0 b

variable {G : Type} {L : Nat} (H : HaarE K O G L)

theorem cert_w (w : Nat → H.A) (m : R) (hm : O.le K.zero m) (hw : ∀ k, H.Cert (H.add (w k) (H.neg (H.const m))))
    (k : Nat) : H.Cert (w k) :=
  H.cert_ext _ _ (fun c => by
    show H.ev (H.add (H.add (w k) (H.neg (H.const m))) (H.const m)) c = H.ev (w k) c
    ev_norm
    generalize H.ev (w k) c = t
    lib_ring) (H.cert_add _ _ (hw k) (H.cert_const m hm))

theorem z_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w : Nat → H.A) (m : R) (hm : O.le K.zero m)
    (hmne : m ≠ K.zero) (hw : ∀ k, H.Cert (H.add (w k) (H.neg (H.const m)))) (M : List Bool) :
    O.le K.zero (ZxE K O H w M (H.const K.one)) ∧ ZxE K O H w M (H.const K.one) ≠ K.zero := by
  have c := cert_prodC_ge K O H w m hm hw 0 M
  have p := I_monoE K O H _ _ c
  rw [I_const K O H] at p
  have e : H.I (prodC K O H w 0 M) = ZxE K O H w M (H.const K.one) := by
    unfold ZxE
    apply H.I_ext
    intro c'
    ev_norm
    generalize H.ev (prodC K O H w 0 M) c' = t
    lib_ring
  rw [e] at p
  have q0 := pw_nn K O m hm h1 (cnt M)
  refine ⟨O.le_trans _ _ _ q0 p, fun z => ?_⟩
  rw [z] at p
  exact pw_ne K O m hm hmne h1 h10 (cnt M) (O.le_antisymm _ _ p q0)

variable (F : OF K O)

theorem ew_ge (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w : Nat → H.A) (m : R) (hm : O.le K.zero m)
    (hmne : m ≠ K.zero) (hw : ∀ k, H.Cert (H.add (w k) (H.neg (H.const m)))) (M : List Bool) (y : Nat) :
    O.le m (E K O F (ZxE K O H w M (w y)) (ZxE K O H w M (H.const K.one))) := by
  have zp := z_pos K O H h1 h10 w m hm hmne hw M
  have c := H.cert_mul _ _ (hw y) (cert_prodC K O H w (cert_w K O H w m hm hw) 0 M)
  have p := H.I_pos _ c
  have e : H.I (H.mul (H.add (w y) (H.neg (H.const m))) (prodC K O H w 0 M))
      = K.add (ZxE K O H w M (w y)) (K.neg (K.mul m (ZxE K O H w M (H.const K.one)))) := by
    unfold ZxE
    rw [← H.I_smul, ← I_neg K O H, ← H.I_add]
    apply H.I_ext
    intro c'
    ev_norm
    generalize H.ev (prodC K O H w 0 M) c' = t
    generalize H.ev (w y) c' = u
    lib_ring
  rw [e] at p
  have a := O.add_le_add _ _ _ _ p (O.le_refl (K.mul m (ZxE K O H w M (H.const K.one))))
  have e2 : K.add (K.add (ZxE K O H w M (w y)) (K.neg (K.mul m (ZxE K O H w M (H.const K.one)))))
      (K.mul m (ZxE K O H w M (H.const K.one))) = ZxE K O H w M (w y) := by
    generalize ZxE K O H w M (w y) = s
    generalize K.mul m (ZxE K O H w M (H.const K.one)) = r
    lib_ring
  rw [e2, K.zero_add] at a
  have hi := F.inv_pos _ zp.1 zp.2
  have b := O.mul_le_mul_right _ _ _ a hi
  have e3 : K.mul (K.mul m (ZxE K O H w M (H.const K.one))) (F.inv (ZxE K O H w M (H.const K.one))) = m := by
    rw [K.mul_assoc, F.mul_inv _ zp.2, K.mul_comm, K.one_mul]
  rw [e3] at b
  exact b

/-- **One volume step for every gauge group (code-indexed Haar structure).** -/
theorem vol_step_E (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hv : R) (hh : K.add hv hv = K.one) (hv0 : O.le K.zero hv)
    (P : List (List Nat)) (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → H.A) (Up : H.A) (yi : Nat) (c0 m κ ε K1 u x y : R) (Dg Rr : Nat)
    (hfd : ∀ i, depOn (spP L P i) (H.ev (f i))) (hUp : depOn (p.map nzb) (H.ev Up))
    (hUq : depOn (q.map nzb) (H.ev (wC K O H f c0 yi)))
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (H.add (H.add (H.const c0) (f i)) (H.neg (H.const m))))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (H.add (H.const ε) (H.neg (f i))))
    (hf2 : ∀ i, H.Cert (H.add (H.const ε) (f i)))
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Up))) (hUp2 : H.Cert (H.add (H.const K1) Up))
    (hUq1 : H.Cert (H.add (H.const K1) (H.neg (wC K O H f c0 yi))))
    (hUq2 : H.Cert (H.add (H.const K1) (wC K O H f c0 yi)))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hdeg : ∀ r, memL r P → cnt (P.map (fun q' => touch q' r)) ≤ Dg)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (Dg + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hfar : ∀ i, i < P.length → nthB (ball (fun r => touch r p) P Rr) i = true → touch (nthL P i) q = false)
    (M : List Bool) (hM : M.length = P.length) (hyM : yi < M.length) (hMy : nthB M yi = false) :
    let w : Nat → H.A := wC K O H f c0
    let s := cnt (P.map (fun r => touch r (zadd p q)))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one y) s) (pwR K u Rr))
    let Z := ZxE K O H w M (H.const K.one)
    let Z' := ZxE K O H w (upd M yi true) (H.const K.one)
    O.le (K.neg (K.mul (K.mul hv B) κ)) (K.add (E K O F (ZxE K O H w (upd M yi true) Up) Z') (K.neg (E K O F (ZxE K O H w M Up) Z))) ∧
      O.le (K.add (E K O F (ZxE K O H w (upd M yi true) Up) Z') (K.neg (E K O F (ZxE K O H w M Up) Z))) (K.mul (K.mul hv B) κ) := by
  intro w s B Z Z'
  have g := GapHE.gap_HE K O H DH h1 h10 P hP p q hpL hqL hpq f Up (wC K O H f c0 yi) c0 m κ ε K1 u x y Dg Rr
    hfd hUp hUq hc0 hc1 hm hm1 hκ1 hκm hw he hf1 hf2 hK1 hUp1 hUp2 hUq1 hUq2 hu0 hu1 hx hy hdeg hsmall hxy hfar M hM
  have hw' : ∀ k, H.Cert (H.add (w k) (H.neg (H.const m))) := hw
  have zp := z_pos K O H h1 h10 w m hm hmne hw' M
  have cb := cov_bound K O F _ _ _ _ B zp.1 zp.2 h10 g
  have hκ0 : O.le K.zero κ := O.le_trans _ _ _ h1 hκ1
  exact Lad5E.vol_stepE K O F H h10 w M yi hyM hMy Up m κ (K.mul hv B) hm hmne hκm hκ0
    (hB_nn K O hv B _ hh hv0 cb) zp.2 (ew_ge K O H F h1 h10 w m hm hmne hw' M yi) (half_bnd K O hv B _ hh hv0 cb)

end GapVolE

#print axioms GapVolE.pw_nn
#print axioms GapVolE.pw_ne
#print axioms GapVolE.half_bnd
#print axioms GapVolE.hB_nn
#print axioms GapVolE.cert_w
#print axioms GapVolE.z_pos
#print axioms GapVolE.ew_ge
#print axioms GapVolE.vol_step_E
