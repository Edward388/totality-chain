/-
  ym/AreaTwo — T27, cycle 79: **the two-sided ℤ₂ area law on the full hypercubic box**.
    prs_head          prs (e + 2) = (0, 1) :: X
    PB_split          PB ~ Q ++ S, S the RT flat plaquettes spanning the R×T loop
    lower_box         t^(RT) · Z ≤ N_W              (0 ≤ t ≤ 1)
    two_sided         t^(RT) · Z ≤ N_W ≤ 2^(D|supp W|+1)·2 s^(RT) · Z   (s = 2^(4D) t, 2s ≤ 1, D = 2(d−1))
  so the string tension σ = −lim log⟨W_{R×T}⟩/(RT) lies in [−log(2^(8(d−1)) t), −log t] uniformly in the box.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.FlatLen

namespace AreaTwo

open YMChain LinkIntegral GKS StrongZ2 LatEnc LatList PlaqCert LoopCert CertIdx LoopDot PlaqDot AreaRT BoxPlaq BoxDeg PairSum
  FlatCnt FlatPE FlatLen PermTools AreaLower S2cFinal AnimalSum AnimalDeg AnimalArea AreaExp AreaBox

theorem prs_head : ∀ e : Nat, ∃ X, prs (e + 2) = (0, 1) :: X
  | 0 => ⟨[], rfl⟩
  | e + 1 => by
    obtain ⟨X, hX⟩ := prs_head e
    exact ⟨X ++ (upto (e + 2)).map (fun μ => (μ, e + 2)), by
      show prs (e + 2) ++ (upto (e + 2)).map (fun μ => (μ, e + 2)) = _
      rw [hX]; rfl⟩

theorem perm_map {A B : Type} (f : A → B) : ∀ (a b : List A), a.Perm b → (a.map f).Perm (b.map f) := by
  intro a b h
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact List.Perm.cons (f x) ih
  | swap x y l => exact List.Perm.swap (f x) (f y) (l.map f)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_app_r {A : Type} (c : List A) : ∀ (a b : List A), a.Perm b → (a ++ c).Perm (b ++ c) := by
  intro a b h
  induction h with
  | nil => exact List.Perm.refl c
  | cons x _ ih => exact List.Perm.cons x ih
  | swap x y l => exact List.Perm.swap x y (l ++ c)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem map_app' {A B : Type} (f : A → B) : ∀ a b : List A, (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (map_app' f a b)

def Sf (n d k R T : Nat) (r : List Nat) : List (List Nat) := (FV n k R T r).map (fun v => plV n d k v 0 1)

/-- **PB is a rearrangement of Q ++ S with S the flat surface.** -/
theorem PB_split (n e k R T : Nat) (r : List Nat) : ∃ Q, (PB n (e + 2) k).Perm (Q ++ Sf n (e + 2) k R T r) := by
  obtain ⟨X, hX⟩ := prs_head e
  let F := fun p : Nat × Nat => (inV n k p.1 p.2).map (fun v => plV n (e + 2) k v p.1 p.2)
  have hPB : PB n (e + 2) k = (inV n k 0 1).map (fun v => plV n (e + 2) k v 0 1) ++ bindL X F := by
    show bindL (prs (e + 2)) F = _
    rw [hX]; rfl
  refine ⟨(filt (fun v => !(isF R T r v)) (inV n k 0 1)).map (fun v => plV n (e + 2) k v 0 1) ++ bindL X F, ?_⟩
  rw [hPB]
  have h1 := perm_map (fun v => plV n (e + 2) k v 0 1) _ _ (perm_filt (isF R T r) (inV n k 0 1))
  rw [map_app'] at h1
  refine (perm_app_r _ _ _ h1).trans ?_
  rw [AnimalInj.app_assoc]
  exact perm_app_comm _ _

section Main
variable {R' : Type} (K : DetChain.CRing R') (O : ORing K)

/-- **Lower bound: t^(RT) · Z ≤ N_W on the full box (0 ≤ t ≤ 1).** -/
theorem lower_box (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R') (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (n e k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) :
    O.le (K.mul (pwR K t (R * T)) (N K t (Lt n (e + 2) k) (zl (Lt n (e + 2) k)) (PB n (e + 2) k)))
      (N K t (Lt n (e + 2) k) (Wv n (e + 2) k R T r) (PB n (e + 2) k)) := by
  obtain ⟨Q, hQ⟩ := PB_split n e k R T r
  have hlenPB : ∀ q, memL q (PB n (e + 2) k) → q.length = Lt n (e + 2) k := fun q hq => by
    obtain ⟨v, μ, ν, _, eq⟩ := PB_plaq n (e + 2) k q hq
    rw [eq]; exact len_indV _ _ _
  have hlenQS : ∀ q, memL q (Q ++ Sf n (e + 2) k R T r) → q.length = Lt n (e + 2) k := fun q hq =>
    hlenPB q (perm_mem _ _ hQ.symm q hq)
  have hS : ∀ q, memL q (Sf n (e + 2) k R T r) → q.length = Lt n (e + 2) k := fun q hq =>
    hlenQS q (mem_append_r _ _ _ hq)
  have hQl : ∀ q, memL q Q → q.length = Lt n (e + 2) k := fun q hq => hlenQS q (mem_append_l _ _ _ hq)
  have hW : (Wv n (e + 2) k R T r).length = Lt n (e + 2) k := len_indV _ _ _
  rw [N_perm K t _ _ (len_zl _) _ _ hQ hlenPB, N_perm K t _ _ hW _ _ hQ hlenPB]
  have al := area_lower K O h1 h10 t ht0 ht1 (Lt n (e + 2) k) (Sf n (e + 2) k R T r) hS Q hQl
  have hlenS : (Sf n (e + 2) k R T r).length = R * T := by
    show ((FV n k R T r).map _).length = R * T
    rw [AnimalArea.len_map2, len_FV n k R T r hR hT hr hrv]
  rw [hlenS] at al
  have hn' : (zadd (zl (Lt n (e + 2) k)) (AreaLower.sumL (Sf n (e + 2) k R T r))).length = Lt n (e + 2) k := by
    rw [len_zadd_le _ _ (by rw [len_zl]; exact len_sumL _ _ hS), len_zl]
  have eA := N_eq K t (Q ++ Sf n (e + 2) k R T r) (zadd (zl (Lt n (e + 2) k)) (AreaLower.sumL (Sf n (e + 2) k R T r)))
    (fun q hq => (hlenQS q hq).trans hn'.symm)
  have eB := N_eq K t (Q ++ Sf n (e + 2) k R T r) (Wv n (e + 2) k R T r) (fun q hq => (hlenQS q hq).trans hW.symm)
  rw [hn'] at eA
  rw [hW] at eB
  have pe : PE (zadd (zl (Lt n (e + 2) k)) (AreaLower.sumL (Sf n (e + 2) k R T r))) (Wv n (e + 2) k R T r) :=
    flat_PE n (e + 2) k R T r hR hT hr hrv (Nat.le_add_left 2 e)
  have eq : N K t (Lt n (e + 2) k) (zadd (zl (Lt n (e + 2) k)) (AreaLower.sumL (Sf n (e + 2) k R T r))) (Q ++ Sf n (e + 2) k R T r) =
      N K t (Lt n (e + 2) k) (Wv n (e + 2) k R T r) (Q ++ Sf n (e + 2) k R T r) := by
    rw [eA, eB, G_congr K t _ _ _ pe]
  rw [eq] at al
  exact al

/-- **Two-sided ℤ₂ area law on the full box: t^(RT) Z ≤ N_W ≤ 2^(D|supp W|+1)(s^(RT) + s^(RT)) Z.** -/
theorem two_sided (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R') (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (n e k R T D : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)
    (hD : D + 2 = (e + 2) + (e + 2))
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (K.mul (nsm K (2 ^ (D * 4)) K.one) t)) K.one) :
    O.le (K.mul (pwR K t (R * T)) (N K t (Lt n (e + 2) k) (zl (Lt n (e + 2) k)) (PB n (e + 2) k)))
      (N K t (Lt n (e + 2) k) (Wv n (e + 2) k R T r) (PB n (e + 2) k)) ∧
    O.le (N K t (Lt n (e + 2) k) (Wv n (e + 2) k R T r) (PB n (e + 2) k))
      (K.mul (K.mul (nsm K (2 ^ (D * nz (Wv n (e + 2) k R T r) + 1)) K.one)
        (K.add (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (R * T)) (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (R * T))))
        (N K t (Lt n (e + 2) k) (zl (Lt n (e + 2) k)) (PB n (e + 2) k))) :=
  ⟨lower_box K O h1 h10 t ht0 ht1 n e k R T r hR hT hr hrv,
   area_box K O h1 t ht0 n (e + 2) k R T D r hR hT hr hrv (Nat.le_add_left 2 e) hD hs⟩

end Main

end AreaTwo

#print axioms AreaTwo.prs_head
#print axioms AreaTwo.perm_map
#print axioms AreaTwo.perm_app_r
#print axioms AreaTwo.map_app'
#print axioms AreaTwo.Sf
#print axioms AreaTwo.PB_split
#print axioms AreaTwo.lower_box
#print axioms AreaTwo.two_sided
