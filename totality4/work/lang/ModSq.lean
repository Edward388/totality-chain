/-
  lang/ModSq — T49 (O3') (iii): **(c u + sN)·(c ū + s'N) ≡ c² u ū (mod N)** in coefficient form.
    sc            c·u (coefficientwise)
    gt_sc_mul     (c u)·(c v) has coefficients c²·(u v)(b)
    modn_sc       W(b) = c u(b) + s ⇒ W ≡ c u (mod N)
    modn_gsig     W ≡ W' ⇒ σ_d W ≡ σ_d W'
    sq_form       W(b) = c u(b) + s ⇒ ∃ s₁, (W·σ_(−1)W)(b) = c²·(u·σ_(−1)u)(b) + s₁
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.ModN
import lang.CycGal
import lang.StickBB

namespace ModSq

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing ModN

variable (m : Nat)

def sc (c : Int) (u : V Int (m + 1)) : V Int (m + 1) := tb m (fun b => c * gt LibInt.intR m u b)

theorem sum_sc (c d : Int) (f : Zp m → Int) : ∀ l : List (Zp m),
    sumK LibInt.intR (fun a => (c * d) * f a) l = (c * d) * sumK LibInt.intR f l
  | [] => by show (0 : Int) = c * d * 0; lib_int
  | a :: l => by
    show c * d * f a + sumK LibInt.intR (fun a => (c * d) * f a) l = c * d * (f a + sumK LibInt.intR f l)
    rw [sum_sc c d f l]; lib_int

theorem gt_sc_mul (c : Int) (u v : V Int (m + 1)) (b : Zp m) :
    gt LibInt.intR m (gmul LibInt.intR m (sc m c u) (sc m c v)) b = c * c * gt LibInt.intR m (gmul LibInt.intR m u v) b := by
  rw [gt_mul, gt_mul]
  exact (sumK_ext LibInt.intR _
    (fun a => (c * c) * (gt LibInt.intR m u a * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))))
    (fun a => by
      show gt LibInt.intR m (sc m c u) a * gt LibInt.intR m (sc m c v) ((ring m).add b ((ring m).neg a)) = _
      unfold sc
      rw [gt_tb, gt_tb]
      lib_int) (L m)).trans
    (sum_sc m c c (fun a => gt LibInt.intR m u a * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))) (L m))

theorem modn_sc (c s : Int) (W u : V Int (m + 1)) (h : ∀ b, gt LibInt.intR m W b = c * gt LibInt.intR m u b + s) :
    ModN m W (sc m c u) := ⟨s, fun b => by unfold sc; rw [gt_tb]; exact h b⟩

theorem modn_gsig (d : Zp m) (W W' : V Int (m + 1)) (h : ModN m W W') :
    ModN m (CycGal.gsig LibInt.intR m d W) (CycGal.gsig LibInt.intR m d W') := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun b => by rw [CycGal.gt_gsig, CycGal.gt_gsig]; exact ht _⟩

theorem gsig_sc (d : Zp m) (c : Int) (u : V Int (m + 1)) :
    CycGal.gsig LibInt.intR m d (sc m c u) = sc m c (CycGal.gsig LibInt.intR m d u) :=
  ext LibInt.intR m _ _ (fun b => by unfold sc; rw [CycGal.gt_gsig, gt_tb, gt_tb, CycGal.gt_gsig])

/-- **(c u + sN)·σ_(−1)(c u + sN) ≡ c² u ū (mod N)**. -/
theorem sq_form (c s : Int) (W u : V Int (m + 1)) (h : ∀ b, gt LibInt.intR m W b = c * gt LibInt.intR m u b + s) :
    ∃ s₁, ∀ b, gt LibInt.intR m (gmul LibInt.intR m W (StickBB.J m W)) b
      = c * c * gt LibInt.intR m (gmul LibInt.intR m u (StickBB.J m u)) b + s₁ := by
  have h1 : ModN m W (sc m c u) := modn_sc m c s W u h
  have h2 : ModN m (StickBB.J m W) (sc m c (StickBB.J m u)) := by
    have := modn_gsig m (StickBB.e m) W (sc m c u) h1
    show ModN m (CycGal.gsig LibInt.intR m (StickBB.e m) W) (sc m c (CycGal.gsig LibInt.intR m (StickBB.e m) u))
    rw [← gsig_sc]; exact this
  have h3 := modn_mul m W (sc m c u) (StickBB.J m W) h1
  have h4 := modn_mul m (StickBB.J m W) (sc m c (StickBB.J m u)) (sc m c u) h2
  rw [gm_comm LibInt.intR m (StickBB.J m W) (sc m c u), gm_comm LibInt.intR m (sc m c (StickBB.J m u)) (sc m c u)] at h4
  obtain ⟨t, ht⟩ := modn_trans m _ _ _ h3 h4
  exact ⟨t, fun b => by rw [ht b, gt_sc_mul]⟩

end ModSq

#print axioms ModSq.sum_sc
#print axioms ModSq.gt_sc_mul
#print axioms ModSq.modn_sc
#print axioms ModSq.modn_gsig
#print axioms ModSq.gsig_sc
#print axioms ModSq.sq_form
