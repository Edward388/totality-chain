/-
  ym/Join — T45, cycle 54 (Lad2, any finite gauge group): in the duplicated system, polymers that do not join p and q
  have zero weight.

  Duplicated fields y (values in G × G), plaquette fluctuations f_i symmetric under exchange of the copies, observables
  F_p, F_q antisymmetric (F_p = U_p − U_p′), depending on the links of p resp. q, with p and q sharing no link.
  A_p = closure of A from the plaquettes touching p (Seeds.clS), A_q = A ∖ A_p.
    disjN_nth          disjoint link vectors have disjoint supports, pointwise
    prodW_swap         symmetric f_i ⇒ Π_A f is symmetric
    len_pairs          G nonempty ⇒ G × G nonempty
    vanish_join        if no plaquette of A_p touches q, then aW(A) = 0 for χ = F_p F_q
  (A_q is detached from p and A_p by the closure fixpoint; the p-part integrates to 0 by antisymmetry, Dup.dup_anti.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Dup

namespace Join

open YMChain LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Dup AreaG

variable {R : Type} (K : DetChain.CRing R) {G : Type}

theorem disjN_nth : ∀ (p q : List Nat) (l : Nat), disjN p q → nthB (p.map nzb) l = true → nthB (q.map nzb) l = false
  | [], _, _, _, h => absurd h Bool.noConfusion
  | _ :: _, [], _, _, _ => rfl
  | a :: p, b :: q, 0, h, hp => by
    show nzb b = false
    cases h.1 with
    | inl ha => rw [ha] at hp; exact absurd hp Bool.noConfusion
    | inr hb => rw [hb]; rfl
  | _ :: p, _ :: q, l + 1, h, hp => disjN_nth p q l h.2 hp

theorem prodW_swap (f : Nat → List (G × G) → R) (hfs : ∀ i y, f i (swapL y) = f i y) (y : List (G × G)) :
    ∀ (k : Nat) (A : List Bool), prodW K f k A (swapL y) = prodW K f k A y
  | _, [] => rfl
  | k, a :: A => by
    show K.mul (if a = true then f k (swapL y) else K.one) (prodW K f (k + 1) A (swapL y))
      = K.mul (if a = true then f k y else K.one) (prodW K f (k + 1) A y)
    rw [hfs, prodW_swap f hfs y (k + 1) A]

theorem len_pairs (els : List G) (h : 1 ≤ els.length) : 1 ≤ (pairs els).length := by
  cases els with
  | nil => exact absurd h (Nat.not_succ_le_zero 0)
  | cons a rest =>
    show 1 ≤ ((a, a) :: (rest.map (fun b => (a, b)) ++ joinL (rest.map (fun a' => (a :: rest).map (fun b => (a', b)))))).length
    exact Nat.succ_le_succ (Nat.zero_le _)

variable (O : ORing K)

/-- **Polymers that do not join p and q vanish** (duplicated system). -/
theorem vanish_join (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (els : List G) (hels : 1 ≤ els.length)
    (L : Nat) (P : List (List Nat)) (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → List (G × G) → R) (Fp Fq : List (G × G) → R)
    (hfd : ∀ i, depOn (spP L P i) (f i)) (hFp : depOn (p.map nzb) Fp) (hFq : depOn (q.map nzb) Fq)
    (hfs : ∀ i y, f i (swapL y) = f i y) (hFpa : ∀ y, Fp (swapL y) = K.neg (Fp y))
    (A : List Bool) (hA : A.length = P.length)
    (hnj : ∀ i, i < P.length → nthB (clS (fun r => touch r p) P A) i = true → touch (nthL P i) q = false) :
    aW K (pairs els) L f (fun y => K.mul (Fp y) (Fq y)) A = K.zero := by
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
  have ind := indep K (pairs els) S T _ _ (hSl.trans hTl.symm) hST hF hH
  rw [hSl] at ind
  have z : sumK K (fun y => K.mul (Fp y) (prodW K f 0 Ap y)) (cfgs (pairs els) L) = K.zero :=
    dup_anti K O els L _ (fun y => by rw [hFpa, prodW_swap K f hfs y 0 Ap, Signed.neg_mul'])
  rw [z, DetChain.zero_mul'] at ind
  have hg1 := pwN_ge_one K O h1 _ (natR_ge_one K O h1 _ (len_pairs els hels)) L
  have hgne : pwN K (natR K (pairs els).length) L ≠ K.zero := fun hz => by
    rw [hz] at hg1; exact h10 (O.le_antisymm _ _ hg1 h1)
  refine O.pos_mul_eq_zero _ _ (O.le_trans _ _ _ h1 hg1) hgne ?_
  show K.mul _ (sumK K _ _) = K.zero
  rw [← ind]
  congr 1
  refine sumK_ext K _ _ (fun y => ?_) _
  show K.mul (K.mul (Fp y) (Fq y)) (prodW K f 0 A y) = _
  have eA : A = orB Ap Aq := hspl.1
  conv => lhs; rw [eA]
  rw [prodW_or K f y 0 Ap Aq (hApl.trans hAql.symm) hspl.2.1]
  have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
    rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
  exact mul4 _ _ _ _

end Join

#print axioms Join.disjN_nth
#print axioms Join.prodW_swap
#print axioms Join.vanish_join
