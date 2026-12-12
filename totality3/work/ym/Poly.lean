/-
  ym/Poly — T45, cycle 48 (Lad2, any finite gauge group, any dimension): the exact cluster identity.

  Data: plaquette link vectors P (N of them, length L), loop vector n, fields c ∈ cfgs els L, plaquette fluctuations
  f i depending only on the links of plaquette i, Wilson loop χ depending only on the links of n, weight c₀ + f i.
    aW A = Σ_x χ(x) Π_{i∈A} f_i(x),  a0 D = Σ_x Π_{i∈D} f_i(x)
    ZW M = Σ_x χ(x) Π_{i∈M} (c₀ + f_i(x)),  Z0 M = Σ_x Π_{i∈M} (c₀ + f_i(x))
    ZW_exp, Z0_exp     ZW M = Σ_{S⊆M} c₀^{|M∖S|} aW S,   Z0 M = Σ_{D⊆M} c₀^{|M∖D|} a0 D
    touch_of_nth, uSupp_nth, supp_disj      the links of a detached part D are disjoint from those of A and of n
    pair_fact          |G|^L aW(A ∪ D) = aW A · a0 D                 (D detached from A and the loop; Indep)
  (The regrouping into Σ_{A conn} c₀^{…} aW(A) Z0(M ∖ X(A)) is the next cycle.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Expand
import ym.Approx

namespace Poly

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx

variable {R : Type} (K : DetChain.CRing R) {G : Type}

theorem touch_of_nth : ∀ (p q : List Nat) (l : Nat), nthB (p.map nzb) l = true → nthB (q.map nzb) l = true →
    touch p q = true
  | [], _, _, h, _ => absurd h Bool.noConfusion
  | _ :: _, [], _, _, h => absurd h Bool.noConfusion
  | a :: p, b :: q, 0, h1, h2 => by
    show ((nzb a && nzb b) || touch p q) = true
    have e1 : nzb a = true := h1
    have e2 : nzb b = true := h2
    rw [e1, e2]; rfl
  | a :: p, b :: q, l + 1, h1, h2 => by
    show ((nzb a && nzb b) || touch p q) = true
    rw [touch_of_nth p q l h1 h2, Bool.or_true]

theorem uSupp_nth (L : Nat) (sp : Nat → List Bool) (hsp : ∀ i, (sp i).length = L) (l : Nat) :
    ∀ (k : Nat) (A : List Bool), nthB (uSupp L sp k A) l = true →
      ∃ j, j < A.length ∧ nthB A j = true ∧ nthB (sp (k + j)) l = true
  | _, [], h => by
    show ∃ j, j < 0 ∧ _
    have : nthB (fz L) l = false := nth_fz L l
    rw [show uSupp L sp _ [] = fz L from rfl, this] at h
    exact absurd h Bool.noConfusion
  | k, true :: A, h => by
    have h' : nthB (orB (sp k) (uSupp L sp (k + 1) A)) l = true := h
    rw [Cluster.nth_orB _ _ l ((hsp k).trans (len_uSupp L sp hsp (k + 1) A).symm)] at h'
    cases e : nthB (sp k) l with
    | true => exact ⟨0, Nat.succ_pos _, rfl, e⟩
    | false =>
      rw [e, Bool.false_or] at h'
      obtain ⟨j, hj, h1, h2⟩ := uSupp_nth L sp hsp l (k + 1) A h'
      exact ⟨j + 1, Nat.succ_lt_succ hj, h1, by rw [Nat.add_succ, ← Nat.succ_add]; exact h2⟩
  | k, false :: A, h => by
    obtain ⟨j, hj, h1, h2⟩ := uSupp_nth L sp hsp l (k + 1) A h
    exact ⟨j + 1, Nat.succ_lt_succ hj, h1, by rw [Nat.add_succ, ← Nat.succ_add]; exact h2⟩

def padB : Nat → List Bool → List Bool
  | 0, _ => []
  | L + 1, [] => false :: padB L []
  | L + 1, b :: x => b :: padB L x

theorem len_padB : ∀ (L : Nat) (x : List Bool), (padB L x).length = L
  | 0, _ => rfl
  | L + 1, [] => congrArg Nat.succ (len_padB L [])
  | L + 1, _ :: x => congrArg Nat.succ (len_padB L x)

theorem padB_eq : ∀ (L : Nat) (x : List Bool), x.length = L → padB L x = x
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h Nat.noConfusion
  | _ + 1, [], h => absurd h Nat.noConfusion
  | L + 1, b :: x, h => by
    show b :: padB L x = b :: x
    rw [padB_eq L x (Nat.succ.inj h)]

theorem len_map' (p : List Nat) : (p.map nzb).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ p ih => exact congrArg Nat.succ ih

section
variable (els : List G) (L : Nat) (P : List (List Nat)) (n : List Nat) (f : Nat → List G → R) (χ : List G → R) (c0 : R)

def aW (A : List Bool) : R := sumK K (fun x => K.mul (χ x) (prodW K f 0 A x)) (cfgs els L)
def a0 (D : List Bool) : R := sumK K (fun x => prodW K f 0 D x) (cfgs els L)
def ZW (M : List Bool) : R :=
  sumK K (fun x => K.mul (χ x) (prodW K (fun i x => K.add c0 (f i x)) 0 M x)) (cfgs els L)
def Z0 (M : List Bool) : R := sumK K (fun x => prodW K (fun i x => K.add c0 (f i x)) 0 M x) (cfgs els L)

theorem ZW_exp (M : List Bool) :
    ZW K els L f χ c0 M = sumK K (fun S => if andB S M = S then
      K.mul (pwR K c0 (cnt (andB M (notB S)))) (aW K els L f χ S) else K.zero) (bools M.length) := by
  show sumK K _ (cfgs els L) = _
  rw [sumK_ext K _ _ (fun x => by rw [expand K c0 f x 0 M, mul_sumK]), sumK_swap]
  refine sumK_ext K _ _ (fun S => ?_) _
  by_cases e : andB S M = S
  · rw [ip e]
    show sumK K (fun x => K.mul (χ x) (if andB S M = S then _ else _)) _ = _
    rw [sumK_ext K _ _ (fun x => by rw [ip e]), aW, mul_sumK]
    exact sumK_ext K _ _ (fun x => by rw [← K.mul_assoc, K.mul_comm (χ x), K.mul_assoc]) _
  · rw [ineg e]
    exact (sumK_ext K _ _ (fun x => by rw [ineg e, DetChain.mul_zero]) _).trans (sum_zero K _)

theorem Z0_exp (M : List Bool) :
    Z0 K els L f c0 M = sumK K (fun S => if andB S M = S then
      K.mul (pwR K c0 (cnt (andB M (notB S)))) (a0 K els L f S) else K.zero) (bools M.length) := by
  show sumK K _ (cfgs els L) = _
  rw [sumK_ext K _ _ (fun x => expand K c0 f x 0 M), sumK_swap]
  refine sumK_ext K _ _ (fun S => ?_) _
  by_cases e : andB S M = S
  · rw [ip e, sumK_ext K _ _ (fun x => ip e), a0, mul_sumK]
  · rw [ineg e]
    exact (sumK_ext K _ _ (fun x => ineg e) _).trans (sum_zero K _)

/-- Support of plaquette `i`, padded to length `L`. -/
def spP (L : Nat) (P : List (List Nat)) (i : Nat) : List Bool := padB L ((nthL P i).map nzb)

/-- The links of a part detached from `A` and the loop are disjoint from those of `A` and the loop. -/
theorem supp_disj (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (A D : List Bool) (hA : A.length = P.length) (hD : D.length = P.length)
    (hDs : ∀ i, i < P.length → nthB D i = true → touch (nthL P i) n = false ∧ anyT P A (nthL P i) = false) :
    disjM (orB (n.map nzb) (uSupp L (spP L P) 0 A)) (uSupp L (spP L P) 0 D) := by
  have hsp : ∀ i, (spP L P i).length = L := fun i => len_padB L _
  have hsn : (n.map nzb).length = L := (len_map' n).trans hn
  refine disj_of_off _ _ (by rw [len_orB L _ _ hsn (len_uSupp L _ hsp 0 A), len_uSupp L _ hsp 0 D]) (fun l hl => ?_)
  obtain ⟨j, hj, hDj, hsj⟩ := uSupp_nth L (spP L P) hsp l 0 D hl
  rw [Nat.zero_add] at hsj
  have hjP : j < P.length := by rw [← hD]; exact hj
  have hsj' : nthB ((nthL P j).map nzb) l = true := by
    have := hsj; unfold spP at this; rw [padB_eq L _ ((len_map' _).trans (hP j hjP))] at this; exact this
  have hd := hDs j hjP hDj
  rw [Cluster.nth_orB _ _ l (hsn.trans (len_uSupp L _ hsp 0 A).symm)]
  cases e1 : nthB (n.map nzb) l with
  | true => rw [touch_of_nth _ _ l hsj' e1] at hd; exact absurd hd.1 Bool.noConfusion
  | false =>
    cases e2 : nthB (uSupp L (spP L P) 0 A) l with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hAi, hsi⟩ := uSupp_nth L (spP L P) hsp l 0 A e2
      rw [Nat.zero_add] at hsi
      have hiP : i < P.length := by rw [← hA]; exact hi
      have hsi' : nthB ((nthL P i).map nzb) l = true := by
        have := hsi; unfold spP at this; rw [padB_eq L _ ((len_map' _).trans (hP i hiP))] at this; exact this
      have := anyT_of P A (nthL P j) i hAi (touch_of_nth _ _ l hsj' hsi') hiP
      rw [hd.2] at this
      exact absurd this Bool.noConfusion

/-- **Pair factorization**: a part detached from `A` and the loop integrates independently. -/
theorem pair_fact (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχ : depOn (n.map nzb) χ) (hf : ∀ i, depOn (spP L P i) (f i))
    (A D : List Bool) (hA : A.length = P.length) (hD : D.length = P.length) (hdisj : disjM A D)
    (hDs : ∀ i, i < P.length → nthB D i = true → touch (nthL P i) n = false ∧ anyT P A (nthL P i) = false) :
    K.mul (pwN K (natR K els.length) L) (aW K els L f χ (orB A D)) = K.mul (aW K els L f χ A) (a0 K els L f D) := by
  have hsp : ∀ i, (spP L P i).length = L := fun i => len_padB L _
  have hsn : (n.map nzb).length = L := (len_map' n).trans hn
  let S := orB (n.map nzb) (uSupp L (spP L P) 0 A)
  let T := uSupp L (spP L P) 0 D
  have hSl : S.length = L := len_orB L _ _ hsn (len_uSupp L _ hsp 0 A)
  have hTl : T.length = L := len_uSupp L _ hsp 0 D
  have hF : depOn S (fun x => K.mul (χ x) (prodW K f 0 A x)) :=
    depOn_mul K _ _ χ (prodW K f 0 A) (hsn.trans (len_uSupp L _ hsp 0 A).symm) hχ (depOn_prodW K L _ hsp f hf 0 A)
  have hH : depOn T (prodW K f 0 D) := depOn_prodW K L _ hsp f hf 0 D
  have ind := indep K els S T _ _ (hSl.trans hTl.symm) (supp_disj L P n hP hn A D hA hD hDs) hF hH
  rw [hSl] at ind
  show K.mul _ (sumK K _ (cfgs els L)) = K.mul (sumK K _ (cfgs els L)) (sumK K _ (cfgs els L))
  rw [← ind]
  congr 1
  exact sumK_ext K _ _ (fun x => by rw [prodW_or K f x 0 A D (hA.trans hD.symm) hdisj, K.mul_assoc]) _

theorem cnt_split3 : ∀ (M X A D : List Bool), M.length = X.length → A.length = X.length → D.length = X.length →
    (∀ i, nthB A i = true → nthB X i = true) → (∀ i, nthB D i = true → nthB X i = false) →
    cnt (andB M (notB (orB A D))) = cnt (andB (andB M X) (notB A)) + cnt (andB (andB M (notB X)) (notB D))
  | [], [], [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, [], _, _, h, _, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], _, _, h, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _, _ => absurd h Nat.noConfusion
  | [], [], _ :: _, _, _, h, _, _, _ => absurd h Nat.noConfusion
  | [], [], [], _ :: _, _, _, h, _, _ => absurd h Nat.noConfusion
  | m :: M, x :: X, a :: A, d :: D, hM, hA, hD, hAX, hDX => by
    have ih := cnt_split3 M X A D (Nat.succ.inj hM) (Nat.succ.inj hA) (Nat.succ.inj hD)
      (fun i h => hAX (i + 1) h) (fun i h => hDX (i + 1) h)
    have k1 : a = true → x = true := hAX 0
    have k2 : d = true → x = false := hDX 0
    show cnt ((m && !(a || d)) :: andB M (notB (orB A D)))
      = cnt (((m && x) && !a) :: andB (andB M X) (notB A)) + cnt (((m && !x) && !d) :: andB (andB M (notB X)) (notB D))
    cases m <;> cases x <;> cases a <;> cases d <;>
      first
      | exact ih
      | exact congrArg (· + 1) ih
      | exact (congrArg (· + 1) ih).trans (Nat.add_right_comm _ _ _)
      | exact absurd (k1 rfl) (by decide)
      | exact absurd (k2 rfl) (by decide)

theorem le_orB_l (A D : List Bool) (h : A.length = D.length) : leB A (orB A D) :=
  leB_of _ _ (len_orB _ A D rfl h.symm).symm (fun i hi => by rw [Cluster.nth_orB A D i h, hi]; rfl)

theorem le_orB_r (A D : List Bool) (h : A.length = D.length) : leB D (orB A D) :=
  leB_of _ _ (h.symm.trans (len_orB _ A D rfl h.symm).symm) (fun i hi => by rw [Cluster.nth_orB A D i h, hi, Bool.or_true])

/-- **Characterisation of the regrouping condition.** -/
theorem cond_eq (A D : List Bool) (hA : A.length = P.length) (hD : D.length = P.length) :
    (A = clS (fun q => touch q n) P (orB A D) ∧
        D = andB (orB A D) (notB (clS (fun q => touch q n) P (orB A D))))
      ↔ (clS (fun q => touch q n) P A = A ∧ andB D (notB (Xm n P A)) = D) := by
  let σ : List Nat → Bool := fun q => touch q n
  have hS : (orB A D).length = P.length := len_orB _ A D hA hD
  constructor
  · intro h
    have hcl : clS σ P A = A := by
      have := cl_idem (Vs σ P) P.length (hV σ P) (orB A D) hS
      have e : Closure.cl (Vs σ P) P.length (orB A D) = A := h.1.symm
      rw [e] at this
      exact this
    refine ⟨hcl, ?_⟩
    have hCl : (clS σ P (orB A D)).length = P.length := cl_len (Vs σ P) P.length (hV σ P) _ hS
    refine ext_nth _ _ (len_andB _ _ (by rw [len_notB, len_Xm n P A hA, hD])) (fun i => ?_)
    rw [nth_andB]
    by_cases hi : i < P.length
    · cases eD : nthB D i with
      | false => rfl
      | true =>
        have e2 : nthB D i = nthB (andB (orB A D) (notB (clS σ P (orB A D)))) i := congrArg (fun z => nthB z i) h.2
        rw [eD, nth_andB, Cluster.nth_notB _ i (by rw [hCl]; exact hi)] at e2
        have hSi : nthB (orB A D) i = true := by
          cases e : nthB (orB A D) i
          · rw [e, Bool.false_and] at e2; exact absurd e2 (by decide)
          · rfl
        have hCi : nthB (clS σ P (orB A D)) i = false := by
          cases e : nthB (clS σ P (orB A D)) i
          · rfl
          · rw [hSi, e] at e2; exact absurd e2 (by decide)
        have hr : (σ (nthL P i) || anyT P (clS σ P (orB A D)) (nthL P i)) = false := by
          cases e : (σ (nthL P i) || anyT P (clS σ P (orB A D)) (nthL P i))
          · rfl
          · have := closed σ P (orB A D) hS i hi hSi e
            rw [hCi] at this; exact absurd this Bool.noConfusion
        have hAC : clS σ P (orB A D) = A := h.1.symm
        rw [hAC] at hr hCi
        have hr' : (touch (nthL P i) n || anyT P A (nthL P i)) = false := hr
        rw [Cluster.nth_notB _ i (by rw [len_Xm n P A hA]; exact hi), Xm, Cluster.nth_orB A _ i (hA.trans (len_map _ P).symm),
          nth_map _ P i hi, hCi]
        show (true && !(false || (touch (nthL P i) n || anyT P A (nthL P i)))) = true
        rw [hr']; rfl
    · rw [nthB_ge D i (by rw [hD]; exact Nat.le_of_not_lt hi)]; rfl
  · intro h
    have off := fun i hi hDi => off_Xm n P A D hA hD h.2 i hi hDi
    have hdisj : disjM A D := disj_of_off A D (hA.trans hD.symm) (fun i hDi => by
      by_cases hi : i < P.length
      · exact (off i hi hDi).1
      · rw [nthB_ge D i (by rw [hD]; exact Nat.le_of_not_lt hi)] at hDi; exact absurd hDi Bool.noConfusion)
    have hcu : clS σ P (orB A D) = A :=
      Cluster.cl_union σ P A D hA hD h.1 hdisj (fun i hi hDi => ⟨(off i hi hDi).2.1, (off i hi hDi).2.2⟩)
    refine ⟨hcu.symm, ?_⟩
    show D = andB (orB A D) (notB (clS σ P (orB A D)))
    rw [hcu]
    exact (Cluster.rest_eq A D (hA.trans hD.symm) hdisj).symm

theorem sub_right : ∀ (D M Y : List Bool), andB D (andB M Y) = D → andB D Y = D
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h
  | d :: D, m :: M, y :: Y, h => by
    have a := (Ratio.cons_iff _ _ _ _).1 h
    show (d && y) :: andB D Y = d :: D
    rw [sub_right D M Y a.2]
    have e : (d && (m && y)) = d := a.1
    cases d <;> cases m <;> cases y <;> first | rfl | exact absurd e (by decide)

/-- **Exact cluster identity** for any finite gauge group. -/
theorem cluster_id (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχ : depOn (n.map nzb) χ) (hf : ∀ i, depOn (spP L P i) (f i)) (M : List Bool) (hM : M.length = P.length) :
    K.mul (pwN K (natR K els.length) L) (ZW K els L f χ c0 M)
      = sumK K (fun A => if clS (fun q => touch q n) P A = A ∧ andB A M = A then
          K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aW K els L f χ A))
            (Z0 K els L f c0 (andB M (notB (Xm n P A)))) else K.zero) (bools P.length) := by
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  have hmem := ChangeVar2D.mem_bools_len N
  let gL := pwN K (natR K els.length) L
  let cS : List Bool → List Bool := clS σ P
  let dS : List Bool → List Bool := fun S => andB S (notB (cS S))
  have hc : ∀ S, S.length = N → (cS S).length = N := fun S hS => cl_len (Vs σ P) N (hV σ P) S hS
  have hsplit : ∀ S, S.length = N → S = orB (cS S) (dS S) ∧ disjM (cS S) (dS S) ∧ (dS S).length = S.length :=
    fun S hS => split_mask (cS S) S (cl_le (Vs σ P) N (hV σ P) S hS)
  have hd : ∀ S, S.length = N → (dS S).length = N := fun S hS => (hsplit S hS).2.2.trans hS
  let Φ : List Bool → R := fun S => K.mul gL (if andB S M = S then
    K.mul (pwR K c0 (cnt (andB M (notB S)))) (aW K els L f χ S) else K.zero)
  rw [ZW_exp, mul_sumK, hM]
  show sumK K Φ (bools N) = _
  rw [Signed.bij_sum K N cS dS Φ hc hd (fun S hS => (hsplit S hS).1)]
  refine sumK_ext_mem K _ _ (bools N) (fun A hA => ?_)
  have hAl := hmem A hA
  have hXl : (Xm n P A).length = N := len_Xm n P A hAl
  have hMX : (andB M (notB (Xm n P A))).length = N := (len_andB M _ (by rw [len_notB, hXl, hM])).trans hM
  -- per D
  have term : ∀ D, D.length = N →
      (if A = cS (orB A D) ∧ D = dS (orB A D) then Φ (orB A D) else K.zero)
        = (if clS σ P A = A ∧ andB A M = A then
            (if andB D (andB M (notB (Xm n P A))) = D then
              K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aW K els L f χ A))
                (K.mul (pwR K c0 (cnt (andB (andB M (notB (Xm n P A))) (notB D)))) (a0 K els L f D))
            else K.zero) else K.zero) := by
    intro D hDl
    have ce := cond_eq P n A D hAl hDl
    have hADl : (orB A D).length = N := len_orB _ A D hAl hDl
    by_cases cnd : A = cS (orB A D) ∧ D = dS (orB A D)
    · rw [ip cnd]
      have c2 := ce.1 cnd
      have hDX : andB D (notB (Xm n P A)) = D := c2.2
      have off := fun i hi hDi => off_Xm n P A D hAl hDl hDX i hi hDi
      have hdisj : disjM A D := disj_of_off A D (hAl.trans hDl.symm) (fun i hDi => by
        by_cases hi : i < N
        · exact (off i hi hDi).1
        · rw [nthB_ge D i (by rw [hDl]; exact Nat.le_of_not_lt hi)] at hDi; exact absurd hDi Bool.noConfusion)
      show K.mul gL (if andB (orB A D) M = orB A D then _ else K.zero) = _
      by_cases cM : andB (orB A D) M = orB A D
      · have hAM : andB A M = A := sub_of_le A _ M (le_orB_l A D (hAl.trans hDl.symm)) cM
        have hDM : andB D M = D := sub_of_le D _ M (le_orB_r A D (hAl.trans hDl.symm)) cM
        rw [ip cM, ip ⟨c2.1, hAM⟩, ip (and_sub2 D M _ hDM hDX)]
        -- c0-power split
        have hAX : ∀ i, nthB A i = true → nthB (Xm n P A) i = true := fun i hi => by
          have hiN : i < N := by
            cases Nat.lt_or_ge i N with
            | inl h => exact h
            | inr h => rw [nthB_ge A i (by rw [hAl]; exact h)] at hi; exact absurd hi Bool.noConfusion
          rw [Xm, Cluster.nth_orB A _ i (hAl.trans (len_map _ P).symm), hi]; rfl
        have hDX' : ∀ i, nthB D i = true → nthB (Xm n P A) i = false := fun i hi => by
          have hiN : i < N := by
            cases Nat.lt_or_ge i N with
            | inl h => exact h
            | inr h => rw [nthB_ge D i (by rw [hDl]; exact h)] at hi; exact absurd hi Bool.noConfusion
          have o := off i hiN hi
          rw [Xm, Cluster.nth_orB A _ i (hAl.trans (len_map _ P).symm), nth_map _ P i hiN, o.1, o.2.1, o.2.2]; rfl
        have hcnt := cnt_split3 M (Xm n P A) A D (hM.trans hXl.symm) (hAl.trans hXl.symm) (hDl.trans hXl.symm) hAX hDX'
        rw [hcnt, GKS.pwR_add]
        have pf := pair_fact K els L P n f χ hP hn hχ hf A D hAl hDl hdisj (fun i hi hDi => ⟨(off i hi hDi).2.1, (off i hi hDi).2.2⟩)
        -- gL · (cA cD · aW(A∪D)) = (cA aW A)(cD a0 D)
        show K.mul gL (K.mul (K.mul (pwR K c0 _) (pwR K c0 _)) (aW K els L f χ (orB A D))) = _
        rw [← K.mul_assoc, K.mul_comm gL, K.mul_assoc, pf]
        have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
          rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
        exact mul4 _ _ _ _
      · rw [ineg cM, DetChain.mul_zero]
        by_cases cA : clS σ P A = A ∧ andB A M = A
        · rw [ip cA]
          by_cases cD : andB D (andB M (notB (Xm n P A))) = D
          · exact absurd (or_sub A D M cA.2 (Approx.andB_assoc_sub D M _ cD (hM.trans (by rw [len_notB, hXl])))) cM
          · rw [ineg cD]
        · rw [ineg cA]
    · rw [ineg cnd]
      by_cases cA : clS σ P A = A ∧ andB A M = A
      · rw [ip cA]
        by_cases cD : andB D (andB M (notB (Xm n P A))) = D
        · exact absurd (ce.2 ⟨cA.1, sub_right D M _ cD⟩) cnd
        · rw [ineg cD]
      · rw [ineg cA]
  rw [sumK_ext_mem K _ _ (bools N) (fun D hD => term D (hmem D hD))]
  by_cases cA : clS σ P A = A ∧ andB A M = A
  · rw [ip cA, Z0_exp K els L f c0 _, hMX, mul_sumK]
    refine sumK_ext K _ _ (fun D => ?_) _
    rw [ip cA]
    by_cases cD : andB D (andB M (notB (Xm n P A))) = D
    · rw [ip cD, ip cD]
    · rw [ineg cD, ineg cD, DetChain.mul_zero]
  · rw [ineg cA]
    exact (sumK_ext K _ _ (fun D => ineg cA) _).trans (sum_zero K _)

end

end Poly

#print axioms Poly.touch_of_nth
#print axioms Poly.uSupp_nth
#print axioms Poly.ZW_exp
#print axioms Poly.Z0_exp
#print axioms Poly.supp_disj
#print axioms Poly.pair_fact
#print axioms Poly.cnt_split3
#print axioms Poly.cond_eq
#print axioms Poly.cluster_id
