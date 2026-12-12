/-
  lang/WWbar — T49 (O3') assembly (norm side): **W = A·σ_(−1)B with A Ā ≡ a·1, B B̄ ≡ b·1 (mod N) ⇒ W W̄ ≡ ab·1**.
    J_inv       σ_(−1)σ_(−1) = id
    gt_one      (1)(b) = [b = 0]
    sc_mul_l    (c u)·v = c (u v) coefficientwise
    ww          coefficient form: W W̄ (b) = ab·[b = 0] + s
  With a = b = p^(ℓ−2) (CycAbar, BBNorm and N(α) = p) this is hypothesis hX of StickCond.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.ModSq

namespace WWbar

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing ModN

variable (m : Nat)

theorem J_inv (v : V Int (m + 1)) : StickBB.J m (StickBB.J m v) = v := by
  show CycGal.gsig LibInt.intR m (StickBB.e m) (CycGal.gsig LibInt.intR m (StickBB.e m) v) = v
  rw [StickBB.gsig_comp, StickBB.e_sq]
  exact ext LibInt.intR m _ _ (fun b => by
    rw [CycGal.gt_gsig, show (ring m).mul b (ring m).one = b by lib_ring])

theorem gt_one (b : Zp m) : gt LibInt.intR m (gone LibInt.intR m) b = delta LibInt.intR b (ring m).zero := gt_tb LibInt.intR m _ b

theorem sum_scal (c : Int) (f : Zp m → Int) : ∀ l : List (Zp m),
    sumK LibInt.intR (fun a => c * f a) l = c * sumK LibInt.intR f l
  | [] => by show (0 : Int) = c * 0; lib_int
  | a :: l => by
    show c * f a + sumK LibInt.intR (fun a => c * f a) l = c * (f a + sumK LibInt.intR f l)
    rw [sum_scal c f l]; lib_int

theorem sc_mul_l (c : Int) (u v : V Int (m + 1)) (b : Zp m) :
    gt LibInt.intR m (gmul LibInt.intR m (ModSq.sc m c u) v) b = c * gt LibInt.intR m (gmul LibInt.intR m u v) b := by
  rw [gt_mul, gt_mul]
  exact (sumK_ext LibInt.intR _
    (fun a => c * (gt LibInt.intR m u a * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))))
    (fun a => by
      show gt LibInt.intR m (ModSq.sc m c u) a * gt LibInt.intR m v ((ring m).add b ((ring m).neg a)) = _
      unfold ModSq.sc
      rw [gt_tb]
      lib_int) (L m)).trans
    (sum_scal m c (fun a => gt LibInt.intR m u a * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))) (L m))

/-- **W W̄ ≡ ab (mod N)**. -/
theorem ww (A B : V Int (m + 1)) (a b sA sB : Int)
    (hA : ∀ x, gt LibInt.intR m (gmul LibInt.intR m A (StickBB.J m A)) x = a * delta LibInt.intR x (ring m).zero + sA)
    (hB : ∀ x, gt LibInt.intR m (gmul LibInt.intR m B (StickBB.J m B)) x = b * delta LibInt.intR x (ring m).zero + sB) :
    ∃ s, ∀ x, gt LibInt.intR m (gmul LibInt.intR m (gmul LibInt.intR m A (StickBB.J m B))
        (StickBB.J m (gmul LibInt.intR m A (StickBB.J m B)))) x
      = a * b * delta LibInt.intR x (ring m).zero + s := by
  have hJ : StickBB.J m (gmul LibInt.intR m A (StickBB.J m B))
      = gmul LibInt.intR m (StickBB.J m A) B := by
    show CycGal.gsig LibInt.intR m (StickBB.e m) (gmul LibInt.intR m A (StickBB.J m B)) = _
    rw [CycGal.gsig_mul LibInt.intR m (StickBB.e m) (StickBB.e m) (StickBB.e_sq m)]
    show gmul LibInt.intR m (StickBB.J m A) (StickBB.J m (StickBB.J m B)) = _
    rw [J_inv]
  have hre : gmul LibInt.intR m (gmul LibInt.intR m A (StickBB.J m B)) (gmul LibInt.intR m (StickBB.J m A) B)
      = gmul LibInt.intR m (gmul LibInt.intR m A (StickBB.J m A)) (gmul LibInt.intR m B (StickBB.J m B)) := by
    show (gring LibInt.intR m).mul ((gring LibInt.intR m).mul A (StickBB.J m B)) ((gring LibInt.intR m).mul (StickBB.J m A) B)
      = (gring LibInt.intR m).mul ((gring LibInt.intR m).mul A (StickBB.J m A)) ((gring LibInt.intR m).mul B (StickBB.J m B))
    generalize StickBB.J m A = JA
    generalize StickBB.J m B = JB
    lib_ring
  rw [hJ, hre]
  have h1 : ModN m (gmul LibInt.intR m A (StickBB.J m A)) (ModSq.sc m a (gone LibInt.intR m)) :=
    ModSq.modn_sc m a sA _ _ (fun x => by rw [hA x, gt_one])
  have h2 : ModN m (gmul LibInt.intR m B (StickBB.J m B)) (ModSq.sc m b (gone LibInt.intR m)) :=
    ModSq.modn_sc m b sB _ _ (fun x => by rw [hB x, gt_one])
  have h3 := modn_mul m _ _ (gmul LibInt.intR m B (StickBB.J m B)) h1
  have h4 := modn_mul m _ _ (ModSq.sc m a (gone LibInt.intR m)) h2
  rw [gm_comm LibInt.intR m (gmul LibInt.intR m B (StickBB.J m B)),
    gm_comm LibInt.intR m (ModSq.sc m b (gone LibInt.intR m))] at h4
  obtain ⟨t, ht⟩ := modn_trans m _ _ _ h3 h4
  refine ⟨t, fun x => ?_⟩
  rw [ht x, sc_mul_l, gm_one]
  unfold ModSq.sc
  rw [gt_tb, gt_one]
  lib_int

end WWbar

#print axioms WWbar.J_inv
#print axioms WWbar.gt_one
#print axioms WWbar.sum_scal
#print axioms WWbar.sc_mul_l
#print axioms WWbar.ww
