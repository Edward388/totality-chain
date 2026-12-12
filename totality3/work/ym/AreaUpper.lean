/-
  ym/AreaUpper — T45, cycle 34 (Lad1, ℤ₂, every dimension): the upper area law, uniform in the volume.

  ℤ₂ lattice gauge theory on any finite set of plaquettes P (any dimension, any boundary), weight Π_q (1 + t U_q),
  t = tanh β = u · x. Hypotheses, all local:
    hdeg   every plaquette shares a link with at most Dg plaquettes of P      (Dg = 8d − 11 on Z^d suffices)
    hxy    x (1 + y)^Dg ≤ y                                                    (e.g. y = 1, x = 2^(−Dg))
    hm     every plaquette set A with ∂A = W has at least m plaquettes        (m = area of W)
    s      the number of plaquettes sharing a link with W                     (≤ 2(d−1)|W|)
  Then
    area_upper_G     G_W ≤ u^m (1 + y)^s · G_0
    area_upper       N_W ≤ u^m (1 + y)^s · Z,   i.e.   ⟨W⟩ ≤ (1 + y)^s · u^Area(W)
  The constants do not depend on P: the bound holds uniformly in the volume. With GKS (ym/AreaLower:
  ⟨W⟩ ≥ t^Area) this brackets ⟨W⟩ between two area laws at small t — rung Lad1's area-law part.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Count

namespace AreaUpper

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Tail Count

variable {R : Type} (K : DetChain.CRing R)

def tr : Nat → List Bool
  | 0 => []
  | N + 1 => true :: tr N

theorem len_tr : ∀ N, (tr N).length = N
  | 0 => rfl
  | N + 1 => congrArg Nat.succ (len_tr N)

theorem andB_tr : ∀ A : List Bool, andB A (tr A.length) = A
  | [] => rfl
  | a :: A => by
    show (a && true) :: andB A (tr A.length) = a :: A
    rw [Bool.and_true, andB_tr A]

theorem andB_tr' : ∀ M : List Bool, andB (tr M.length) M = M
  | [] => rfl
  | a :: M => by
    show (true && a) :: andB (tr M.length) M = a :: M
    rw [Bool.true_and, andB_tr' M]

theorem cnt_tr : ∀ N, cnt (tr N) = N
  | 0 => rfl
  | N + 1 => congrArg Nat.succ (cnt_tr N)

theorem DW_eq_D (x : R) (n : List Nat) (P : List (List Nat)) :
    DW K x n P = D K x (fun q => touch q n) P (tr P.length) := by
  refine sumK_ext_mem K _ _ (bools P.length) (fun A hA => ?_)
  have hl := ChangeVar2D.mem_bools_len P.length A hA
  have e : andB A (tr P.length) = A := by rw [← hl]; exact andB_tr A
  by_cases h : Closure.cl (V n P) P.length A = A
  · rw [ip h, ip ⟨e, h⟩]
  · rw [ineg h, ineg (fun h' => h h'.2)]

variable (O : ORing K)

/-- **Upper area law for the surface sums.** -/
theorem area_upper_G (h1 : O.le K.zero K.one) (u x y : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (n : List Nat) (P : List (List Nat)) (Dg m : Nat)
    (hdeg : ∀ v, v < P.length → cnt (P.map (fun q => touch q (nthL P v))) ≤ Dg)
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hm : ∀ A : List Bool, A.length = P.length → evenAll (zadd n (bdS P A)) = true → m ≤ cnt A) :
    O.le (G K (K.mul u x) n P)
      (K.mul (K.mul (pwR K u m) (pwR K (K.add K.one y) (cnt (P.map (fun q => touch q n)))))
        (G K (K.mul u x) (zl n.length) P)) := by
  have ht : O.le K.zero (K.mul u x) := O.mul_nonneg _ _ hu0 hx
  have f := factor K O h1 (K.mul u x) ht n P
  have c := CW_tail K O h1 u x hu0 hu1 hx n P m hm
  have d := D_bound K O h1 x y hx hy P Dg hdeg hxy P.length (fun q => touch q n) (tr P.length) (len_tr _)
    (by rw [cnt_tr]; exact Nat.le_refl _)
  rw [← len_map (fun q => touch q n) P, andB_tr', len_map] at d
  rw [← DW_eq_D] at d
  have G0nn : O.le K.zero (G K (K.mul u x) (zl n.length) P) := G_nn K O h1 _ ht P _
  have d' := O.mul_le_mul_right _ _ _ d (AreaLower.pw_nn K O u hu0 h1 m)
  rw [K.mul_comm (DW K x n P), K.mul_comm (pwR K (K.add K.one y) _)] at d'
  have cd := O.le_trans _ _ _ c d'
  exact O.le_trans _ _ _ f (O.mul_le_mul_right _ _ _ cd G0nn)

/-- **Upper area law**: `N_W ≤ u^m (1 + y)^s · Z`, i.e. `⟨W⟩ ≤ (1 + y)^s u^Area`, uniformly in the volume. -/
theorem area_upper (h1 : O.le K.zero K.one) (u x y : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (L : Nat) (n : List Nat) (hn : n.length = L)
    (P : List (List Nat)) (hP : ∀ q, memL q P → q.length = L) (Dg m : Nat)
    (hdeg : ∀ v, v < P.length → cnt (P.map (fun q => touch q (nthL P v))) ≤ Dg)
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hm : ∀ A : List Bool, A.length = P.length → evenAll (zadd n (bdS P A)) = true → m ≤ cnt A) :
    O.le (N K (K.mul u x) L n P)
      (K.mul (K.mul (pwR K u m) (pwR K (K.add K.one y) (cnt (P.map (fun q => touch q n)))))
        (N K (K.mul u x) L (zl L) P)) := by
  have eW := N_eq K (K.mul u x) P n (fun q hq => (hP q hq).trans hn.symm)
  have e0 := N_eq K (K.mul u x) P (zl L) (fun q hq => (hP q hq).trans (len_zl L).symm)
  rw [hn] at eW
  rw [len_zl] at e0
  rw [eW, e0]
  have g := area_upper_G K O h1 u x y hu0 hu1 hx hy n P Dg m hdeg hxy hm
  rw [hn] at g
  have := O.mul_le_mul_right _ _ _ g (two_pow_nn K O h1 L)
  rw [K.mul_comm (pwR K (two K) L) (G K _ n P), K.mul_comm (pwR K (two K) L) (G K _ (zl L) P), ← K.mul_assoc]
  exact this

end AreaUpper

#print axioms AreaUpper.andB_tr
#print axioms AreaUpper.DW_eq_D
#print axioms AreaUpper.area_upper_G
#print axioms AreaUpper.area_upper
