/-
  ym/DupHC — T45C-g1 step 6: ym/DupH over a certified Haar structure (ym/HaarSOS.HaarC), for the strong-coupling
  gap of every gauge group of T45C: the duplicated system and the vanishing of polymers that do not join p and q.
  Same proofs as ym/DupH (only the algebraic fields of the Haar structure are used); DupHaar here also lifts
  certificates of one copy to the doubled system (lift_cert_fst/snd), used by ym/GapHC.

  DupH: a Haar structure H2 on fields with values in G × G (two independent copies), with
    lift_fst/snd    functions of one copy are admissible,
    factor          H2.I(φ(x) ψ(x′)) = H.I φ · H.I ψ            (independence of the copies; product measure)
    swap            H2.I(Φ ∘ swap) = H2.I Φ                    (exchangeability)
    dup_anti_H       antisymmetric Φ ⇒ H2.I Φ = 0
    vanish_join_H    as Join.vanish_join, over H2

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Heat2D
import ym.HaarPolyC

namespace DupHC

open YMChain LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Dup HaarSOS HaarPolyC Join

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarC K O G L)

structure DupHaar where
  H2 : HaarC K O (G × G) L
  lift_fst : ∀ φ : List G → R, H.adm φ → H2.adm (fun y => φ (fstL y))
  lift_snd : ∀ φ : List G → R, H.adm φ → H2.adm (fun y => φ (sndL y))
  factor : ∀ φ ψ : List G → R, H.adm φ → H.adm ψ →
    H2.I (fun y => K.mul (φ (fstL y)) (ψ (sndL y))) = K.mul (H.I φ) (H.I ψ)
  swap : ∀ Φ : List (G × G) → R, H2.adm Φ → H2.I (fun y => Φ (swapL y)) = H2.I Φ
  lift_cert_fst : ∀ φ : List G → R, H.Cert φ → H2.Cert (fun y => φ (fstL y))
  lift_cert_snd : ∀ φ : List G → R, H.Cert φ → H2.Cert (fun y => φ (sndL y))

variable (D : DupHaar K O H)

theorem dup_anti_H (Φ : List (G × G) → R) (hΦ : D.H2.adm Φ) (h : ∀ y, Φ (swapL y) = K.neg (Φ y)) :
    D.H2.I Φ = K.zero := by
  have e := D.swap Φ hΦ
  rw [D.H2.I_ext _ _ h, I_neg K O D.H2 Φ hΦ] at e
  refine two_zero K O _ ?_
  calc K.add (D.H2.I Φ) (D.H2.I Φ) = K.add (D.H2.I Φ) (K.neg (D.H2.I Φ)) := by rw [e]
    _ = K.zero := K.add_neg _

theorem vanish_join_H (h1 : O.le K.zero K.one) (P : List (List Nat)) (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → List (G × G) → R) (Fp Fq : List (G × G) → R)
    (hfd : ∀ i, depOn (spP L P i) (f i)) (hFp : depOn (p.map nzb) Fp) (hFq : depOn (q.map nzb) Fq)
    (hfs : ∀ i y, f i (swapL y) = f i y) (hFpa : ∀ y, Fp (swapL y) = K.neg (Fp y))
    (hfa : ∀ i, D.H2.adm (f i)) (hFpad : D.H2.adm Fp) (hFqad : D.H2.adm Fq)
    (A : List Bool) (hA : A.length = P.length)
    (hnj : ∀ i, i < P.length → nthB (clS (fun r => touch r p) P A) i = true → touch (nthL P i) q = false) :
    aWH K O D.H2 f (fun y => K.mul (Fp y) (Fq y)) A = K.zero := by
  let σp : List Nat → Bool := fun r => touch r p
  let N := P.length
  let Ap := clS σp P A
  let Aq := andB A (notB Ap)
  have hsp : ∀ i, (spP L P i).length = L := fun i => len_padB L _
  have hApl : Ap.length = N := cl_len (Vs σp P) N (hV σp P) A hA
  have hspl := split_mask Ap A (cl_le (Vs σp P) N (hV σp P) A hA)
  have hAql : Aq.length = N := hspl.2.2.trans hA
  have hpn : (p.map nzb).length = L := (len_map' p).trans hpL
  have hqn : (q.map nzb).length = L := (len_map' q).trans hqL
  -- plaquettes of A_q touch neither p nor A_p
  have hoff : ∀ j, j < N → nthB Aq j = true → touch (nthL P j) p = false ∧ anyT P Ap (nthL P j) = false := by
    intro j hj hq'
    have e : nthB (andB A (notB Ap)) j = true := hq'
    rw [nth_andB, Cluster.nth_notB _ j (by rw [hApl]; exact hj)] at e
    cases eA : nthB A j <;> cases eP : nthB Ap j <;> rw [eA, eP] at e
    · exact absurd e Bool.noConfusion
    · exact absurd e Bool.noConfusion
    · cases er : (σp (nthL P j) || anyT P (clS σp P A) (nthL P j)) with
      | true =>
        have := closed σp P A hA j hj eA er
        rw [show clS σp P A = Ap from rfl, eP] at this; exact absurd this Bool.noConfusion
      | false =>
        have hf' : (touch (nthL P j) p || anyT P Ap (nthL P j)) = false := er
        cases e1 : touch (nthL P j) p with
        | true => rw [e1] at hf'; exact absurd hf' Bool.noConfusion
        | false => rw [e1, Bool.false_or] at hf'; exact ⟨rfl, hf'⟩
    · exact absurd e Bool.noConfusion
  -- the two supports
  let S := orB (p.map nzb) (uSupp L (spP L P) 0 Ap)
  let T := orB (q.map nzb) (uSupp L (spP L P) 0 Aq)
  have hSl : S.length = L := len_orB L _ _ hpn (len_uSupp L _ hsp 0 Ap)
  have hTl : T.length = L := len_orB L _ _ hqn (len_uSupp L _ hsp 0 Aq)
  have spnth : ∀ i l, i < N → nthB (spP L P i) l = true → nthB ((nthL P i).map nzb) l = true := fun i l hi h => by
    unfold spP at h; rw [padB_eq L _ ((len_map' _).trans (hP i hi))] at h; exact h
  have hST : disjM S T := by
    refine disj_of_off S T (hSl.trans hTl.symm) (fun l hl => ?_)
    show nthB (orB (p.map nzb) (uSupp L (spP L P) 0 Ap)) l = false
    rw [Cluster.nth_orB _ _ l (hpn.trans (len_uSupp L _ hsp 0 Ap).symm)]
    have hT' : nthB (orB (q.map nzb) (uSupp L (spP L P) 0 Aq)) l = true := hl
    rw [Cluster.nth_orB _ _ l (hqn.trans (len_uSupp L _ hsp 0 Aq).symm)] at hT'
    cases eq : nthB (q.map nzb) l with
    | true =>
      -- l is a link of q
      have hpl : nthB (p.map nzb) l = false := by
        cases e : nthB (p.map nzb) l
        · rfl
        · rw [disjN_nth p q l hpq e] at eq; exact absurd eq Bool.noConfusion
      rw [hpl, Bool.false_or]
      cases eu : nthB (uSupp L (spP L P) 0 Ap) l with
      | false => rfl
      | true =>
        obtain ⟨i, hi, hAi, hsi⟩ := uSupp_nth L (spP L P) hsp l 0 Ap eu
        rw [Nat.zero_add] at hsi
        have hiN : i < N := by rw [← hApl]; exact hi
        have := touch_of_nth _ _ l (spnth i l hiN hsi) eq
        rw [hnj i hiN hAi] at this; exact absurd this Bool.noConfusion
    | false =>
      rw [eq, Bool.false_or] at hT'
      obtain ⟨j, hj, hAqj, hsj⟩ := uSupp_nth L (spP L P) hsp l 0 Aq hT'
      rw [Nat.zero_add] at hsj
      have hjN : j < N := by rw [← hAql]; exact hj
      have o := hoff j hjN hAqj
      cases ep : nthB (p.map nzb) l with
      | true => have := touch_of_nth _ _ l (spnth j l hjN hsj) ep; rw [o.1] at this; exact absurd this Bool.noConfusion
      | false =>
        rw [Bool.false_or]
        cases eu : nthB (uSupp L (spP L P) 0 Ap) l with
        | false => rfl
        | true =>
          obtain ⟨i, hi, hAi, hsi⟩ := uSupp_nth L (spP L P) hsp l 0 Ap eu
          rw [Nat.zero_add] at hsi
          have hiN : i < N := by rw [← hApl]; exact hi
          have := anyT_of P Ap (nthL P j) i hAi (touch_of_nth _ _ l (spnth j l hjN hsj) (spnth i l hiN hsi)) hiN
          rw [o.2] at this; exact absurd this Bool.noConfusion
  -- factorization and antisymmetry
  have hF : depOn S (fun y => K.mul (Fp y) (prodW K f 0 Ap y)) :=
    depOn_mul K _ _ Fp _ (hpn.trans (len_uSupp L _ hsp 0 Ap).symm) hFp (depOn_prodW K L _ hsp f hfd 0 Ap)
  have hH : depOn T (fun y => K.mul (Fq y) (prodW K f 0 Aq y)) :=
    depOn_mul K _ _ Fq _ (hqn.trans (len_uSupp L _ hsp 0 Aq).symm) hFq (depOn_prodW K L _ hsp f hfd 0 Aq)
  have ind := D.H2.indep S T _ _ (D.H2.adm_mul _ _ hFpad (adm_prodW K O D.H2 f hfa 0 Ap))
    (D.H2.adm_mul _ _ hFqad (adm_prodW K O D.H2 f hfa 0 Aq)) hSl hTl hST hF hH
  have z : D.H2.I (fun y => K.mul (Fp y) (prodW K f 0 Ap y)) = K.zero :=
    dup_anti_H K O H D _ (D.H2.adm_mul _ _ hFpad (adm_prodW K O D.H2 f hfa 0 Ap))
      (fun y => by rw [hFpa, prodW_swap K f hfs y 0 Ap, Signed.neg_mul'])
  rw [z, DetChain.zero_mul'] at ind
  show D.H2.I _ = K.zero
  rw [← ind]
  refine D.H2.I_ext _ _ (fun y => ?_)
  show K.mul (K.mul (Fp y) (Fq y)) (prodW K f 0 A y) = _
  have eA : A = orB Ap Aq := hspl.1
  conv => lhs; rw [eA]
  rw [prodW_or K f y 0 Ap Aq (hApl.trans hAql.symm) hspl.2.1]
  have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
    rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
  exact mul4 _ _ _ _

end DupHC

#print axioms DupHC.dup_anti_H
#print axioms DupHC.vanish_join_H
