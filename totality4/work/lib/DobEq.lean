/-
  lib/DobEq.lean — T46 shared library: invariant weights of one-site updates on L coupled sites (lib/DobScan).
    Bal          detailed balance: π(s) p(s, i, b) = π(s') p(s', i, s_i) with s' = upd s i b
    swap_site    exchanging the value at a site with an independent value, summed over all states
    inv_us       Σ_s π(s) (Us i f)(s) = W Σ π f;   inv_sn  Σ_s π(s) (Sc^n f)(s) = (L W)^n Σ π f
    eq_up, eq_lo approach to equilibrium:  Z Sc^n f (s) and (L W)^n Σ π f differ by at most Z (N W + a)^n Σ d
    two_eq       comparison of two invariant weights
    unique       if a < W then Z' Σ π f = Z Σ π' f: the normalised invariant weight is unique
  All weights are natural numbers.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobScan
import lib.KernelProd
import lib.KernelGap

namespace LibDobEq
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs LibDobScan LibKernelProd

variable {X : Type} (l : List X) (x0 : X)

theorem sum_le_cfg : ∀ (L : Nat) (F G : List X → Nat), (∀ s, s.length = L → F s ≤ G s) → sum natS F (cfg l L) ≤ sum natS G (cfg l L)
  | 0, F, G, h => Nat.add_le_add (h [] rfl) (Nat.le_refl 0)
  | L + 1, F, G, h => by
    rw [sum_cfg natS l F L, sum_cfg natS l G L]
    exact sum_le _ _ (fun a => sum_le_cfg L (fun c => F (a :: c)) (fun c => G (a :: c)) (fun c q => h (a :: c) (congrArg (· + 1) q))) l

theorem sum_eq_cfg (L : Nat) (F G : List X → Nat) (h : ∀ s, s.length = L → F s = G s) : sum natS F (cfg l L) = sum natS G (cfg l L) :=
  Nat.le_antisymm (sum_le_cfg l L F G (fun s q => Nat.le_of_eq (h s q))) (sum_le_cfg l L G F (fun s q => Nat.le_of_eq (h s q).symm))

/-- **Exchange of the value at one site.** -/
theorem swap_site : ∀ (L i : Nat) (_ : i < L) (G : List X → X → Nat),
    sum natS (fun s => sum natS (fun b => G s b) l) (cfg l L) = sum natS (fun s => sum natS (fun b => G (upd s i b) (nthD x0 s i)) l) (cfg l L)
  | 0, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | L + 1, 0, _, G => by
    rw [sum_cfg natS l _ L, sum_cfg natS l _ L, sum_swap natS _ (cfg l L) l, sum_swap natS _ (cfg l L) l]
    exact sum_ext natS _ _ (fun c => sum_swap natS (fun a b => G (a :: c) b) l l) _
  | L + 1, i + 1, h, G => by
    rw [sum_cfg natS l _ L, sum_cfg natS l _ L]
    exact sum_ext natS _ _ (fun a => swap_site L i (Nat.le_of_succ_le_succ h) (fun c b => G (a :: c) b)) l

variable (p : List X → Nat → X → Nat) (W : Nat)

/-- Detailed balance on states of L sites. -/
def Bal (L : Nat) (π : List X → Nat) : Prop :=
  ∀ i, i < L → ∀ s, s.length = L → ∀ b, π s * p s i b = π (upd s i b) * p (upd s i b) i (nthD x0 s i)

section Inv
variable (hW : ∀ s i, sum natS (p s i) l = W) (L : Nat) (π : List X → Nat) (hb : Bal x0 p L π)

include hW hb in
/-- **One update keeps the weight.** -/
theorem inv_us (i : Nat) (hi : i < L) (f : List X → Nat) :
    sum natS (fun s => π s * Us l p i f s) (cfg l L) = W * sum natS (fun s => π s * f s) (cfg l L) := by
  have e1 : ∀ s, s.length = L → π s * Us l p i f s
      = sum natS (fun b => π (upd s i b) * p (upd s i b) i (nthD x0 s i) * f (upd s i b)) l := fun s q =>
    (mul_sum natS (π s) (fun b => p s i b * f (upd s i b)) l).trans (sum_ext natS _ _ (fun b => by
      show π s * (p s i b * f (upd s i b)) = _
      rw [← hb i hi s q b]; exact (natS.mul_assoc _ _ _).symm) l)
  rw [sum_eq_cfg l L _ _ e1, ← swap_site l x0 L i hi (fun t x => π t * p t i x * f t)]
  refine (sum_ext natS _ (fun s => W * (π s * f s)) (fun s => ?_) _).trans (mul_sum natS W _ _).symm
  refine (sum_ext natS (fun b => π s * p s i b * f s) (fun b => π s * f s * p s i b) (fun b => by
    show π s * p s i b * f s = π s * f s * p s i b
    generalize π s = x; generalize p s i b = y; generalize f s = z; lib_nat) l).trans ?_
  refine (mul_sum natS (π s * f s) (p s i) l).symm.trans ?_
  rw [hW]; exact Nat.mul_comm _ _

theorem sum_sg (F : Nat → List X → Nat) (m : List (List X)) : ∀ L, sum natS (fun s => sg (fun i => F i s) L) m = sg (fun i => sum natS (F i) m) L
  | 0 => by show sum natS (fun _ => 0) m = 0; exact zsum m
  | L + 1 => (sum_add natS (F 0) (fun s => sg (fun i => F (i + 1) s) L) m).trans (congrArg (sum natS (F 0) m + ·) (sum_sg (fun i => F (i + 1)) m L))

theorem sg_const (c : Nat) : ∀ L, sg (fun _ => c) L = L * c
  | 0 => (Nat.zero_mul c).symm
  | L + 1 => by show c + sg (fun _ => c) L = (L + 1) * c; rw [sg_const c L]; lib_nat

include hW hb in
theorem inv_sc (f : List X → Nat) : sum natS (fun s => π s * Sc l p L f s) (cfg l L) = L * W * sum natS (fun s => π s * f s) (cfg l L) := by
  rw [sum_ext natS (fun s => π s * Sc l p L f s) (fun s => sg (fun i => π s * Us l p i f s) L) (fun s => (sg_mul (π s) _ L).symm) _,
    sum_sg (fun i s => π s * Us l p i f s) (cfg l L) L]
  refine Eq.trans (Nat.le_antisymm (sg_le_lt _ (fun _ => W * sum natS (fun s => π s * f s) (cfg l L)) L (fun i hi => Nat.le_of_eq (inv_us l x0 p W hW L π hb i hi f)))
    (sg_le_lt _ _ L (fun i hi => Nat.le_of_eq (inv_us l x0 p W hW L π hb i hi f).symm))) ?_
  rw [sg_const]; generalize sum natS (fun s => π s * f s) (cfg l L) = x; lib_nat

include hW hb in
/-- **n updates keep the weight.** -/
theorem inv_sn (f : List X → Nat) : ∀ n, sum natS (fun s => π s * Sn l p L f n s) (cfg l L) = (L * W) ^ n * sum natS (fun s => π s * f s) (cfg l L)
  | 0 => (Nat.one_mul _).symm
  | n + 1 => by
    refine (inv_sc l x0 p W hW L π hb (Sn l p L f n)).trans ?_
    rw [inv_sn f n]
    show L * W * ((L * W) ^ n * _) = (L * W) ^ n * (L * W) * _
    generalize (L * W) ^ n = x; generalize sum natS (fun s => π s * f s) (cfg l L) = y; lib_nat

end Inv

section Eq
variable (C : Nat → Nat → Nat) (hW : ∀ s i, sum natS (p s i) l = W) (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i))
  (N a : Nat) (ha : ∀ i, sg (fun j => C j i) (N + 1) ≤ a) (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j)

theorem sum_c (π : List X → Nat) (c : Nat) (m : List (List X)) : sum natS (fun s => π s * c) m = sum natS π m * c := (sum_mul natS c π m).symm

theorem c_sum (c : Nat) (F : List X → Nat) (m : List (List X)) : sum natS (fun s => c * F s) m = c * sum natS F m := (mul_sum natS c F m).symm

theorem sum_split (π F : List X → Nat) (c : Nat) (m : List (List X)) :
    sum natS (fun s => π s * (F s + c)) m = sum natS (fun s => π s * F s) m + sum natS π m * c :=
  (sum_ext natS _ (fun s => π s * F s + π s * c) (fun _ => Nat.left_distrib _ _ _) m).trans
    ((sum_add natS (fun s => π s * F s) (fun s => π s * c) m).trans (congrArg (_ + ·) (sum_c π c m)))

include hW hC ha hf in
/-- **Approach to equilibrium, from above.** -/
theorem eq_up (π : List X → Nat) (hb : Bal x0 p (N + 1) π) (n : Nat) (s : List X) (hs : s.length = N + 1) :
    sum natS π (cfg l (N + 1)) * Sn l p (N + 1) f n s
      ≤ ((N + 1) * W) ^ n * sum natS (fun s => π s * f s) (cfg l (N + 1)) + sum natS π (cfg l (N + 1)) * ((N * W + a) ^ n * sg d (N + 1)) := by
  rw [← inv_sn l x0 p W hW (N + 1) π hb f n, ← sum_split π _ _ (cfg l (N + 1)), ← sum_c π _ (cfg l (N + 1))]
  exact sum_le_cfg l (N + 1) _ _ (fun t ht => (Nat.mul_le_mul (Nat.le_refl (π t)) (scan_mix l p W C hW hC N a ha f d hf n s t hs ht)))

include hW hC ha hf in
/-- **Approach to equilibrium, from below.** -/
theorem eq_lo (π : List X → Nat) (hb : Bal x0 p (N + 1) π) (n : Nat) (s : List X) (hs : s.length = N + 1) :
    ((N + 1) * W) ^ n * sum natS (fun s => π s * f s) (cfg l (N + 1))
      ≤ sum natS π (cfg l (N + 1)) * Sn l p (N + 1) f n s + sum natS π (cfg l (N + 1)) * ((N * W + a) ^ n * sg d (N + 1)) := by
  rw [← inv_sn l x0 p W hW (N + 1) π hb f n, ← Nat.left_distrib, ← sum_c π _ (cfg l (N + 1))]
  exact sum_le_cfg l (N + 1) _ _ (fun t ht => (Nat.mul_le_mul (Nat.le_refl (π t)) (scan_mix l p W C hW hC N a ha f d hf n t s ht hs)))

include hW hC ha hf in
/-- **Two invariant weights.** -/
theorem two_eq (π ρ : List X → Nat) (hb : Bal x0 p (N + 1) π) (hb' : Bal x0 p (N + 1) ρ) (n : Nat) :
    ((N + 1) * W) ^ n * (sum natS π (cfg l (N + 1)) * sum natS (fun s => ρ s * f s) (cfg l (N + 1)))
      ≤ ((N + 1) * W) ^ n * (sum natS ρ (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1)))
        + (N * W + a) ^ n * (sum natS ρ (cfg l (N + 1)) * (sum natS π (cfg l (N + 1)) * sg d (N + 1))) := by
  have t := sum_le_cfg l (N + 1) _ _ (fun s hs => Nat.mul_le_mul (Nat.le_refl (ρ s)) (eq_up l x0 p W C hW hC N a ha f d hf π hb n s hs))
  rw [sum_c ρ _ (cfg l (N + 1)), sum_ext natS _ (fun s => sum natS π (cfg l (N + 1)) * (ρ s * Sn l p (N + 1) f n s)) (fun s => by
      generalize sum natS π (cfg l (N + 1)) = x; generalize Sn l p (N + 1) f n s = y; generalize ρ s = z; lib_nat) (cfg l (N + 1)),
    c_sum, inv_sn l x0 p W hW (N + 1) ρ hb' f n] at t
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_))
  · generalize sum natS π (cfg l (N + 1)) = x; generalize ((N + 1) * W) ^ n = y; generalize sum natS (fun s => ρ s * f s) (cfg l (N + 1)) = z; lib_nat
  · generalize sum natS π (cfg l (N + 1)) = x; generalize ((N + 1) * W) ^ n = y; generalize sum natS ρ (cfg l (N + 1)) = z
    generalize sum natS (fun s => π s * f s) (cfg l (N + 1)) = u; generalize (N * W + a) ^ n = v; generalize sg d (N + 1) = q; lib_nat

/-- **An inequality with an exponentially small error holds without it.** -/
theorem no_error (U V A B K : Nat) (hV : 0 < V) (h : V < U) (t : ∀ n, U ^ n * A ≤ U ^ n * B + V ^ n * K) : A ≤ B := by
  obtain ⟨Q, hQ⟩ := Nat.le.dest h
  cases Nat.lt_or_ge B A with
  | inr q => exact q
  | inl q =>
    exfalso
    obtain ⟨r, hr⟩ := Nat.le.dest q
    have small : ∀ n, U ^ n ≤ V ^ n * K := fun n => by
      have e := t n
      rw [← hr] at e
      refine le_cancel (U ^ n * B) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (U ^ n * r)) (Nat.le_of_eq ?_)) (Nat.le_trans e (Nat.le_of_eq (Nat.add_comm _ _))))
      generalize U ^ n = x; show x + x * B + x * r = x * (B + 1 + r); lib_nat
    have pw_e : ∀ (c n : Nat), pw natS c n = c ^ n := fun c n => by
      induction n with
      | zero => rfl
      | succ n ih => show pw natS c n * c = c ^ n * c; rw [ih]
    have big := LibKernelGap.bern (Q + 1) V U (by rw [← hQ]; show V + 1 + Q = Q + 1 + V; lib_nat) (V * K + 1)
    rw [pw_e, pw_e] at big
    have z := Nat.le_trans big (Nat.mul_le_mul (Nat.le_refl V) (small (V * K + 1)))
    have pos := pow_pos' V hV (V * K + 1)
    have z' : V * K + 1 ≤ V * K := by
      refine Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul ?_ (Nat.le_refl _)) (Nat.le_trans z (Nat.le_of_eq ?_))) pos
      · exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le Q)))
      · generalize V ^ (V * K + 1) = x; lib_nat
    exact Nat.not_succ_le_self _ z'

include hW hC ha hf in
/-- **Uniqueness of the invariant weight when a < W.** -/
theorem unique (haW : a < W) (hpos : 0 < N * W + a) (π ρ : List X → Nat) (hb : Bal x0 p (N + 1) π) (hb' : Bal x0 p (N + 1) ρ) :
    sum natS π (cfg l (N + 1)) * sum natS (fun s => ρ s * f s) (cfg l (N + 1))
      = sum natS ρ (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1)) := by
  have h : N * W + a < (N + 1) * W := Nat.le_trans (Nat.add_le_add (Nat.le_refl (N * W)) haW) (Nat.le_of_eq (by lib_nat))
  exact Nat.le_antisymm (no_error _ _ _ _ _ hpos h (two_eq l x0 p W C hW hC N a ha f d hf π ρ hb hb'))
    (no_error _ _ _ _ _ hpos h (two_eq l x0 p W C hW hC N a ha f d hf ρ π hb' hb))

end Eq

end LibDobEq

#print axioms LibDobEq.sum_le_cfg
#print axioms LibDobEq.sum_eq_cfg
#print axioms LibDobEq.swap_site
#print axioms LibDobEq.inv_us
#print axioms LibDobEq.sum_sg
#print axioms LibDobEq.sg_const
#print axioms LibDobEq.inv_sc
#print axioms LibDobEq.inv_sn
#print axioms LibDobEq.sum_c
#print axioms LibDobEq.c_sum
#print axioms LibDobEq.sum_split
#print axioms LibDobEq.eq_up
#print axioms LibDobEq.eq_lo
#print axioms LibDobEq.two_eq
#print axioms LibDobEq.no_error
#print axioms LibDobEq.unique
