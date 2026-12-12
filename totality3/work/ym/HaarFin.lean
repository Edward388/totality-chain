/-
  ym/HaarFin — T45, cycle 58 (Lad3 step 2): every finite group gives a Haar structure (the interface is not vacuous).

  Given ν ≥ 0 with ν · |G| = 1 (e.g. R a field of characteristic 0):
    I F = ν^L Σ_{c ∈ cfgs els L} F c,      J l F c = ν Σ_g F(c[l := g]),      adm = everything.
    pwN_mul, setG_agree, sum_set     auxiliary facts (Σ_c Σ_g F(c[l := g]) = |G| Σ_c F c)
    finHaar                          the instance: all fields of HaarStr.Haar are proved
  So every statement proved for an abstract Haar structure holds for finite gauge groups; for SU(2) the instance is
  Haar's integral on continuous functions (cited, not formalised).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarStr

namespace HaarFin

open YMChain LinkFactor MaskSum Indep MeanZero PolyBound HaarStr

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type}

theorem pwN_mul (a b : R) : ∀ L, K.mul (pwN K a L) (pwN K b L) = pwN K (K.mul a b) L
  | 0 => K.one_mul _
  | L + 1 => by
    show K.mul (K.mul a (pwN K a L)) (K.mul b (pwN K b L)) = K.mul (K.mul a b) (pwN K (K.mul a b) L)
    rw [← pwN_mul a b L]
    rw [K.mul_assoc, ← K.mul_assoc (pwN K a L) b, K.mul_comm (pwN K a L) b, K.mul_assoc b, ← K.mul_assoc a b]

theorem pwN_one : ∀ L, pwN K K.one L = K.one
  | 0 => rfl
  | L + 1 => by show K.mul K.one (pwN K K.one L) = K.one; rw [K.one_mul, pwN_one L]

theorem pwN_nn (a : R) (ha : O.le K.zero a) (h1 : O.le K.zero K.one) : ∀ L, O.le K.zero (pwN K a L)
  | 0 => h1
  | L + 1 => O.mul_nonneg _ _ ha (pwN_nn a ha h1 L)

theorem getO_set : ∀ (c : List G) (l l' : Nat) (g : G), l' ≠ l → getO (setG c l g) l' = getO c l'
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: c, l + 1, l' + 1, g, h => getO_set c l l' g (fun e => h (by rw [e]))

theorem sum_set (els : List G) (F : List G → R) : ∀ (L l : Nat), l < L →
    sumK K (fun c => sumK K (fun g => F (setG c l g)) els) (cfgs els L)
      = K.mul (natR K els.length) (sumK K F (cfgs els L))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, 0, _ => by
    rw [split_cfg, split_cfg, sumK_ext K _ _ (fun h => sumK_swap K _ _ _), ← sumK_swap]
    show sumK K (fun g => sumK K (fun h => sumK K (fun c => F (g :: c)) (cfgs els L)) els) els = _
    rw [sumK_ext K _ _ (fun g => sum_const K _ els), ← mul_sumK]
  | L + 1, l + 1, hl => by
    rw [split_cfg, split_cfg]
    show sumK K (fun h => sumK K (fun c => sumK K (fun g => F (h :: setG c l g)) els) (cfgs els L)) els = _
    rw [sumK_ext K _ _ (fun h => sum_set els (fun c => F (h :: c)) L l (Nat.lt_of_succ_lt_succ hl)), ← mul_sumK]

theorem memL_join {A : Type} (x : A) : ∀ ls : List (List A), memL x (joinL ls) → ∃ l, memL l ls ∧ memL x l
  | [], h => h.elim
  | l :: ls, h => by
    show ∃ l', memL l' (l :: ls) ∧ memL x l'
    have h' : memL x (l ++ joinL ls) := h
    cases GPerm.memL_app x l (joinL ls) h' with
    | inl h1 => exact ⟨l, Or.inl rfl, h1⟩
    | inr h2 =>
      obtain ⟨l', h3, h4⟩ := memL_join x ls h2
      exact ⟨l', Or.inr h3, h4⟩

theorem memL_map' {A B : Type} (f : A → B) (y : B) : ∀ l : List A, memL y (l.map f) → ∃ x, memL x l ∧ y = f x
  | [], h => h.elim
  | a :: l, h => by
    cases h with
    | inl e => exact ⟨a, Or.inl rfl, e⟩
    | inr h' =>
      obtain ⟨x, hx, e⟩ := memL_map' f y l h'
      exact ⟨x, Or.inr hx, e⟩

theorem mem_cfgs_len (els : List G) : ∀ (L : Nat) (c : List G), memL c (cfgs els L) → c.length = L
  | 0, c, h => by
    cases h with
    | inl e => rw [e]; rfl
    | inr h' => exact h'.elim
  | L + 1, c, h => by
    obtain ⟨l, hl, hc⟩ := memL_join c _ h
    obtain ⟨g, _, e⟩ := memL_map' _ l els hl
    rw [e] at hc
    obtain ⟨c', hc', e'⟩ := memL_map' _ c _ hc
    rw [e']
    exact congrArg Nat.succ (mem_cfgs_len els L c' hc')

theorem setG_ge : ∀ (c : List G) (l : Nat) (g : G), c.length ≤ l → setG c l g = c
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | a :: c, l + 1, g, h => by
    show a :: setG c l g = a :: c
    rw [setG_ge c l g (Nat.le_of_succ_le_succ h)]

/-- **The finite-group Haar structure.** -/
def finHaar (els : List G) (L : Nat) (ν : R) (hν : O.le K.zero ν) (h1 : O.le K.zero K.one)
    (hνG : K.mul ν (natR K els.length) = K.one) : HaarStr.Haar K O G L where
  adm := fun _ => True
  adm_add := fun _ _ _ _ => trivial
  adm_mul := fun _ _ _ _ => trivial
  adm_const := fun _ => trivial
  adm_neg := fun _ _ => trivial
  I := fun F => K.mul (pwN K ν L) (sumK K F (cfgs els L))
  I_add := fun F H _ _ => by
    show K.mul _ (sumK K (fun c => K.add (F c) (H c)) _) = _
    rw [sumK_add, K.distrib]
  I_smul := fun a F _ => by
    show K.mul _ (sumK K (fun c => K.mul a (F c)) _) = K.mul a (K.mul _ _)
    rw [← mul_sumK, ← K.mul_assoc, K.mul_comm (pwN K ν L) a, K.mul_assoc]
  I_one := by
    show K.mul (pwN K ν L) (sumK K (fun _ => K.one) (cfgs els L)) = K.one
    rw [cfg_count, K.mul_comm (pwN K (natR K els.length) L) K.one, K.one_mul, pwN_mul, hνG, pwN_one]
  I_pos := fun F _ hF => O.mul_nonneg _ _ (pwN_nn K O ν hν h1 L) (by
    have := MaskSum.sumK_le K O (fun _ => K.zero) F (cfgs els L) (fun c _ => hF c)
    rw [sum_zero] at this; exact this)
  I_ext := fun F H h => by show K.mul _ (sumK K F _) = K.mul _ (sumK K H _); rw [sumK_ext K F H h]
  indep := fun S T F H _ _ hS hT hd hF hH => by
    show K.mul (pwN K ν L) (sumK K (fun c => K.mul (F c) (H c)) (cfgs els L))
      = K.mul (K.mul (pwN K ν L) (sumK K F (cfgs els L))) (K.mul (pwN K ν L) (sumK K H (cfgs els L)))
    have ind := indep K els S T F H (hS.trans hT.symm) hd hF hH
    rw [hS] at ind
    -- ν^L X = ν^L (ν^L |G|^L) X = ν^L ν^L (|G|^L X)
    have e1 : K.mul (pwN K ν L) (pwN K (natR K els.length) L) = K.one := by rw [pwN_mul, hνG, pwN_one]
    calc K.mul (pwN K ν L) (sumK K (fun c => K.mul (F c) (H c)) (cfgs els L))
        = K.mul (pwN K ν L) (K.mul (K.mul (pwN K ν L) (pwN K (natR K els.length) L))
            (sumK K (fun c => K.mul (F c) (H c)) (cfgs els L))) := by rw [e1, K.one_mul]
      _ = K.mul (K.mul (pwN K ν L) (pwN K ν L)) (K.mul (pwN K (natR K els.length) L)
            (sumK K (fun c => K.mul (F c) (H c)) (cfgs els L))) := by
          rw [K.mul_assoc (pwN K ν L) (pwN K (natR K els.length) L), ← K.mul_assoc (pwN K ν L) (pwN K ν L)]
      _ = _ := by
          rw [ind]
          rw [K.mul_assoc, ← K.mul_assoc (pwN K ν L) (sumK K F _) (sumK K H _), K.mul_comm (pwN K ν L) (sumK K F _),
            K.mul_assoc (sumK K F _), ← K.mul_assoc (pwN K ν L) (sumK K F _)]
          rw [K.mul_comm (sumK K F _) (pwN K ν L)]
  J := fun l F c => K.mul ν (sumK K (fun g => F (setG c l g)) els)
  J_adm := fun _ _ _ => trivial
  J_I := fun l F _ => by
    show K.mul (pwN K ν L) (sumK K (fun c => K.mul ν (sumK K (fun g => F (setG c l g)) els)) (cfgs els L))
      = K.mul (pwN K ν L) (sumK K F (cfgs els L))
    by_cases hl : l < L
    · rw [← mul_sumK, sum_set K els F L l hl, ← K.mul_assoc ν (natR K els.length), hνG, K.one_mul]
    · congr 1
      refine sumK_ext_mem K _ _ (cfgs els L) (fun c hc => ?_)
      have hlen := mem_cfgs_len els L c hc
      rw [sumK_ext K _ _ (fun g => by rw [setG_ge c l g (by rw [hlen]; exact Nat.le_of_not_lt hl)]), sum_const,
        ← K.mul_assoc, hνG, K.one_mul]
  J_mul := fun l T F H _ _ hT hdep c => by
    show K.mul ν (sumK K (fun g => K.mul (F (setG c l g)) (H (setG c l g))) els)
      = K.mul (K.mul ν (sumK K (fun g => F (setG c l g)) els)) (H c)
    have hH : ∀ g, H (setG c l g) = H c := fun g => hdep _ _ (fun l' hl' => by
      by_cases e : l' = l
      · rw [e] at hl'; rw [hT] at hl'; exact absurd hl' Bool.noConfusion
      · exact getO_set c l l' g e)
    rw [sumK_ext K _ _ (fun g => by rw [hH g]), ← sumK_mul, K.mul_assoc]

end HaarFin

#print axioms HaarFin.sum_set
#print axioms HaarFin.finHaar
