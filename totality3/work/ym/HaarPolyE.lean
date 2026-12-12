/-
  ym/HaarPolyE — T45C-g1 step 10: the exact cluster identity of ym/HaarPolyC over a code-indexed Haar structure
  (ym/HaarE): observables are codes, the link-weight product is the code product prodC, and every identity is checked
  through the evaluation ev (a ring map) and the extensionality of the integral.
    prodC, ev_prodC        code product of the weights; its evaluation is PosRatio.prodW of the evaluations
    sumC, I_sumC           finite code sums; the integral commutes with them
    gen_expE, ZW_expE, Z0_expE   polymer expansions
    pair_factE             I(χ Π_{A∪D} f) = I(χ Π_A f) · I(Π_D f) for D detached (H.indep)
    cluster_idE            Z_W(M) = Σ_{A conn ⊆ M} c₀^{|(M∩X(A))∖A|} aW(A) Z₀(M ∖ X(A))

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarFin
import ym.HaarE

namespace HaarPolyE

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx Poly Signed
  HaarE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

/-- the code product of the weights over the mask -/
def prodC (f : Nat → H.A) : Nat → List Bool → H.A
  | _, [] => H.const K.one
  | k, b :: M => H.mul (cond b (f k) (H.const K.one)) (prodC f (k + 1) M)

theorem ev_prodC (f : Nat → H.A) : ∀ (k : Nat) (M : List Bool) (c : List G),
    H.ev (prodC K O H f k M) c = prodW K (fun i => H.ev (f i)) k M c
  | _, [], c => H.ev_const _ _
  | k, true :: M, c => by
    have e : H.ev (prodC K O H f k (true :: M)) c = K.mul (H.ev (f k) c) (H.ev (prodC K O H f (k + 1) M) c) :=
      H.ev_mul _ _ c
    rw [e, ev_prodC f (k + 1) M c]
    rfl
  | k, false :: M, c => by
    have e : H.ev (prodC K O H f k (false :: M)) c =
        K.mul (H.ev (H.const K.one) c) (H.ev (prodC K O H f (k + 1) M) c) := H.ev_mul _ _ c
    rw [e, ev_prodC f (k + 1) M c, H.ev_const]
    rfl

theorem prodW_congr' (f g : Nat → List G → R) (h : ∀ i x, f i x = g i x) (x : List G) :
    ∀ (k : Nat) (M : List Bool), prodW K f k M x = prodW K g k M x
  | _, [] => rfl
  | k, b :: M => by
    show K.mul (if b = true then f k x else K.one) (prodW K f (k + 1) M x) =
      K.mul (if b = true then g k x else K.one) (prodW K g (k + 1) M x)
    rw [h k x, prodW_congr' f g h x (k + 1) M]

theorem depOn_congr (S : List Bool) (F F' : List G → R) (e : ∀ c, F c = F' c) (h : depOn S F') : depOn S F :=
  fun c c' a => by rw [e c, e c']; exact h c c' a

/-- finite code sums -/
def sumC {β : Type} (g : β → H.A) : List β → H.A
  | [] => H.const K.zero
  | b :: l => H.add (g b) (sumC g l)

theorem ev_sumC {β : Type} (g : β → H.A) (c : List G) : ∀ l, H.ev (sumC K O H g l) c = sumK K (fun b => H.ev (g b) c) l
  | [] => H.ev_const _ _
  | b :: l => by
    have e : H.ev (sumC K O H g (b :: l)) c = K.add (H.ev (g b) c) (H.ev (sumC K O H g l) c) := H.ev_add _ _ c
    rw [e, ev_sumC g c l]
    rfl

theorem I_sumC {β : Type} (g : β → H.A) : ∀ l, H.I (sumC K O H g l) = sumK K (fun b => H.I (g b)) l
  | [] => I_zero K O H
  | b :: l => by
    have e : H.I (sumC K O H g (b :: l)) = K.add (H.I (g b)) (H.I (sumC K O H g l)) := H.I_add _ _
    rw [e, I_sumC g l]
    rfl

section
variable (f : Nat → H.A) (χ : H.A) (c0 : R)

def wC : Nat → H.A := fun i => H.add (H.const c0) (f i)

def aWE (A : List Bool) : R := H.I (H.mul χ (prodC K O H f 0 A))
def a0E (D : List Bool) : R := H.I (prodC K O H f 0 D)
def ZWE (M : List Bool) : R := H.I (H.mul χ (prodC K O H (wC K O H f c0) 0 M))
def Z0E (M : List Bool) : R := H.I (prodC K O H (wC K O H f c0) 0 M)

theorem ev_wC (c : List G) (M : List Bool) :
    H.ev (prodC K O H (wC K O H f c0) 0 M) c = prodW K (fun i x => K.add c0 (H.ev (f i) x)) 0 M c := by
  rw [ev_prodC]
  exact prodW_congr' K _ _ (fun i x => by
    show H.ev (H.add (H.const c0) (f i)) x = _
    rw [H.ev_add, H.ev_const]) c 0 M

theorem gen_expE (Ψ : H.A) (M : List Bool) :
    H.I (H.mul Ψ (prodC K O H (wC K O H f c0) 0 M))
      = sumK K (fun S => if andB S M = S then
          K.mul (pwR K c0 (cnt (andB M (notB S)))) (H.I (H.mul Ψ (prodC K O H f 0 S))) else K.zero)
          (bools M.length) := by
  let g : List Bool → H.A := fun S => if andB S M = S then
    H.mul (H.const (pwR K c0 (cnt (andB M (notB S))))) (H.mul Ψ (prodC K O H f 0 S)) else H.const K.zero
  have e1 : H.I (H.mul Ψ (prodC K O H (wC K O H f c0) 0 M)) = H.I (sumC K O H g (bools M.length)) := by
    refine H.I_ext _ _ (fun c => ?_)
    rw [H.ev_mul, ev_wC, ev_sumC, expand K c0 (fun i => H.ev (f i)) c 0 M, mul_sumK]
    refine sumK_ext K _ _ (fun S => ?_) _
    show K.mul (H.ev Ψ c) (if andB S M = S then K.mul (pwR K c0 (cnt (andB M (notB S))))
        (prodW K (fun i => H.ev (f i)) 0 S c) else K.zero) =
      H.ev (if andB S M = S then H.mul (H.const (pwR K c0 (cnt (andB M (notB S))))) (H.mul Ψ (prodC K O H f 0 S))
        else H.const K.zero) c
    by_cases e : andB S M = S
    · rw [ip e, ip e, H.ev_mul, H.ev_const, H.ev_mul, ev_prodC, ← K.mul_assoc, K.mul_comm (H.ev Ψ c), K.mul_assoc]
    · rw [ineg e, ineg e, H.ev_const, DetChain.mul_zero]
  rw [e1, I_sumC]
  refine sumK_ext K _ _ (fun S => ?_) _
  show H.I (if andB S M = S then H.mul (H.const (pwR K c0 (cnt (andB M (notB S))))) (H.mul Ψ (prodC K O H f 0 S))
      else H.const K.zero) = _
  by_cases e : andB S M = S
  · rw [ip e, ip e, H.I_smul]
  · rw [ineg e, ineg e, I_zero K O H]

theorem ZW_expE (M : List Bool) :
    ZWE K O H f χ c0 M = sumK K (fun S => if andB S M = S then
      K.mul (pwR K c0 (cnt (andB M (notB S)))) (aWE K O H f χ S) else K.zero) (bools M.length) :=
  gen_expE K O H f c0 χ M

theorem Z0_expE (M : List Bool) :
    Z0E K O H f c0 M = sumK K (fun S => if andB S M = S then
      K.mul (pwR K c0 (cnt (andB M (notB S)))) (a0E K O H f S) else K.zero) (bools M.length) := by
  have e := gen_expE K O H f c0 (H.const K.one) M
  have e1 : Z0E K O H f c0 M = H.I (H.mul (H.const K.one) (prodC K O H (wC K O H f c0) 0 M)) :=
    H.I_ext _ _ (fun x => by rw [H.ev_mul, H.ev_const, K.one_mul])
  rw [e1, e]
  refine sumK_ext K _ _ (fun S => ?_) _
  by_cases c : andB S M = S
  · rw [ip c, ip c]
    show _ = K.mul _ (H.I (prodC K O H f 0 S))
    rw [H.I_ext (H.mul (H.const K.one) (prodC K O H f 0 S)) (prodC K O H f 0 S)
      (fun x => by rw [H.ev_mul, H.ev_const, K.one_mul])]
  · rw [ineg c, ineg c]

variable (P : List (List Nat)) (n : List Nat)

theorem pair_factE (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχ : depOn (n.map nzb) (H.ev χ)) (hf : ∀ i, depOn (spP L P i) (H.ev (f i)))
    (A D : List Bool) (hA : A.length = P.length) (hD : D.length = P.length) (hdisj : disjM A D)
    (hDs : ∀ i, i < P.length → nthB D i = true → touch (nthL P i) n = false ∧ anyT P A (nthL P i) = false) :
    aWE K O H f χ (orB A D) = K.mul (aWE K O H f χ A) (a0E K O H f D) := by
  have hsp : ∀ i, (spP L P i).length = L := fun i => len_padB L _
  have hsn : (n.map nzb).length = L := (len_map' n).trans hn
  have hF : depOn (orB (n.map nzb) (uSupp L (spP L P) 0 A)) (H.ev (H.mul χ (prodC K O H f 0 A))) :=
    depOn_congr _ _ (fun x => K.mul (H.ev χ x) (prodW K (fun i => H.ev (f i)) 0 A x))
      (fun x => by rw [H.ev_mul, ev_prodC])
      (depOn_mul K _ _ (H.ev χ) (prodW K (fun i => H.ev (f i)) 0 A) (hsn.trans (len_uSupp L _ hsp 0 A).symm) hχ
        (depOn_prodW K L _ hsp (fun i => H.ev (f i)) hf 0 A))
  have hHd : depOn (uSupp L (spP L P) 0 D) (H.ev (prodC K O H f 0 D)) :=
    depOn_congr _ _ (prodW K (fun i => H.ev (f i)) 0 D) (fun x => ev_prodC K O H f 0 D x)
      (depOn_prodW K L _ hsp (fun i => H.ev (f i)) hf 0 D)
  have ind := H.indep _ _ (H.mul χ (prodC K O H f 0 A)) (prodC K O H f 0 D)
    (len_orB L _ _ hsn (len_uSupp L _ hsp 0 A)) (len_uSupp L _ hsp 0 D) (supp_disj L P n hP hn A D hA hD hDs) hF hHd
  show H.I _ = K.mul (H.I _) (H.I _)
  rw [← ind]
  exact H.I_ext _ _ (fun x => by
    rw [H.ev_mul, H.ev_mul, H.ev_mul, ev_prodC, ev_prodC, ev_prodC,
      prodW_or K (fun i => H.ev (f i)) x 0 A D (hA.trans hD.symm) hdisj, K.mul_assoc])

theorem cluster_idE (hP : ∀ i, i < P.length → (nthL P i).length = L) (hn : n.length = L)
    (hχ : depOn (n.map nzb) (H.ev χ)) (hf : ∀ i, depOn (spP L P i) (H.ev (f i))) (M : List Bool) (hM : M.length = P.length) :
    ZWE K O H f χ c0 M
      = sumK K (fun A => if clS (fun q => touch q n) P A = A ∧ andB A M = A then
          K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aWE K O H f χ A))
            (Z0E K O H f c0 (andB M (notB (Xm n P A)))) else K.zero) (bools P.length) := by
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  have hmem := ChangeVar2D.mem_bools_len N
  let cS : List Bool → List Bool := clS σ P
  let dS : List Bool → List Bool := fun S => andB S (notB (cS S))
  have hc : ∀ S, S.length = N → (cS S).length = N := fun S hS => cl_len (Vs σ P) N (hV σ P) S hS
  have hsplit : ∀ S, S.length = N → S = orB (cS S) (dS S) ∧ disjM (cS S) (dS S) ∧ (dS S).length = S.length :=
    fun S hS => split_mask (cS S) S (cl_le (Vs σ P) N (hV σ P) S hS)
  have hd : ∀ S, S.length = N → (dS S).length = N := fun S hS => (hsplit S hS).2.2.trans hS
  let Φ : List Bool → R := fun S => (if andB S M = S then
    K.mul (pwR K c0 (cnt (andB M (notB S)))) (aWE K O H f χ S) else K.zero)
  rw [ZW_expE K O H f χ c0 M, hM]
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
              K.mul (K.mul (pwR K c0 (cnt (andB (andB M (Xm n P A)) (notB A)))) (aWE K O H f χ A))
                (K.mul (pwR K c0 (cnt (andB (andB M (notB (Xm n P A))) (notB D)))) (a0E K O H f D))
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
      show (if andB (orB A D) M = orB A D then _ else K.zero) = _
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
        have pf := pair_factE K O H f χ P n hP hn hχ hf A D hAl hDl hdisj (fun i hi hDi => ⟨(off i hi hDi).2.1, (off i hi hDi).2.2⟩)
        show K.mul (K.mul (pwR K c0 _) (pwR K c0 _)) (aWE K O H f χ (orB A D)) = _
        rw [pf]
        have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
          rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
        exact mul4 _ _ _ _
      · rw [ineg cM]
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
  · rw [ip cA, Z0_expE K O H f c0 _, hMX, mul_sumK]
    refine sumK_ext K _ _ (fun D => ?_) _
    rw [ip cA]
    by_cases cD : andB D (andB M (notB (Xm n P A))) = D
    · rw [ip cD, ip cD]
    · rw [ineg cD, ineg cD, DetChain.mul_zero]
  · rw [ineg cA]
    exact (sumK_ext K _ _ (fun D => ineg cA) _).trans (sum_zero K _)


end

end HaarPolyE

#print axioms HaarPolyE.ev_prodC
#print axioms HaarPolyE.I_sumC
#print axioms HaarPolyE.gen_expE
#print axioms HaarPolyE.ZW_expE
#print axioms HaarPolyE.Z0_expE
#print axioms HaarPolyE.pair_factE
#print axioms HaarPolyE.cluster_idE
