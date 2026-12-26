/-
  ym/BoxKer — T45, CL1-b3, step 4b, route 3: the lists of ym/LatKer for the periodic slice of sides L = (L1, L2, L3).
  Sites z = (a, b, c), links (z, μ) with μ < 3; σ z p is the sign of the spatial plaquette (z, p) (for the box of ym/TwistRat: −1 on the
  stack x_1 = x_2 = 0 of the plane (1, 2)).
    Ps, Ts     the spatial plaquettes with their signs and the time plaquettes
    ef         the links (z, 0) with a = 0: one time step with these signs carries the flux through the plane (0, 3)
    ef_flat    ef has no flux through the spatial plaquettes
    box_conv   **the partition functions of T time steps without (s = 1, −1 added) and with the flux: nonnegativity of both flux sectors at
               even T and log-convexity in T**, for every L, β, order of truncation and sign function σ
  The partition functions are traces of products of truncated kernels; the comparison with the box partition function truncated as a whole
  is not made here.  Lean 4 core only, no axioms.
-/
import ym.LatKer

namespace BoxKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI
open SliceKer SliceFlux SliceTwist LatKer
open TwistBox (inc inc_lt rg rg_lt fm mem_fm mix)
open BoxMap (dm dm_eq)
open LinkSign (sgB)

abbrev Tr := Nat × Nat × Nat

/-- equal sides -/
abbrev cu (l : Nat) : Tr := (l, l, l)

def In (L : Tr) (z : Tr) : Prop := z.1 < L.1 ∧ z.2.1 < L.2.1 ∧ z.2.2 < L.2.2

/-- the next site in the direction μ -/
def up3 (L : Tr) (z : Tr) : Nat → Tr
  | 0 => (inc L.1 z.1, z.2.1, z.2.2)
  | 1 => (z.1, inc L.2.1 z.2.1, z.2.2)
  | _ + 2 => (z.1, z.2.1, inc L.2.2 z.2.2)

theorem up3_in (L : Tr) (z : Tr) (h : In L z) : ∀ μ, In L (up3 L z μ)
  | 0 => ⟨inc_lt _ _ h.1, h.2.1, h.2.2⟩
  | 1 => ⟨h.1, inc_lt _ _ h.2.1, h.2.2⟩
  | _ + 2 => ⟨h.1, h.2.1, inc_lt _ _ h.2.2⟩

def si (L : Tr) (z : Tr) : Nat := (z.1 * L.2.1 + z.2.1) * L.2.2 + z.2.2

def li (L : Tr) (z : Tr) (μ : Nat) : Nat := si L z * 3 + μ

theorem si_lt (L : Tr) (z : Tr) (h : In L z) : si L z < L.1 * L.2.1 * L.2.2 := mix _ _ _ _ (mix _ _ _ _ h.1 h.2.1) h.2.2

theorem li_lt (L : Tr) (z : Tr) (μ : Nat) (h : In L z) (hμ : μ < 3) : li L z μ < L.1 * L.2.1 * L.2.2 * 3 := mix _ _ _ _ (si_lt L z h) hμ

def sts3 (L : Tr) : List Tr := fm (fun a => fm (fun b => fm (fun c => [(a, b, c)]) (rg L.2.2)) (rg L.2.1)) (rg L.1)

theorem sts3_in (L : Tr) (z : Tr) (h : z ∈ sts3 L) : In L z := by
  obtain ⟨a, ha, h⟩ := mem_fm _ _ _ h
  obtain ⟨b, hb, h⟩ := mem_fm _ _ _ h
  obtain ⟨c, hc, h⟩ := mem_fm _ _ _ h
  cases h with
  | head => exact ⟨rg_lt _ _ ha, rg_lt _ _ hb, rg_lt _ _ hc⟩
  | tail _ h' => nomatch h'

/-- the three spatial planes -/
def pl3 : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2)]

theorem pl3_all (P : Nat × Nat → Prop) (h1 : P (0, 1)) (h2 : P (0, 2)) (h3 : P (1, 2)) : ∀ p, p ∈ pl3 → P p := fun p h => by
  cases h with
  | head => exact h1
  | tail _ h => cases h with
    | head => exact h2
    | tail _ h => cases h with
      | head => exact h3
      | tail _ h => nomatch h

def pq (L : Tr) (σ : Tr → Nat × Nat → Q) (z : Tr) (p : Nat × Nat) : Pq := (σ z p, li L z p.1, li L (up3 L z p.1) p.2, li L (up3 L z p.2) p.1, li L z p.2)

/-- the spatial plaquettes -/
def Ps (L : Tr) (σ : Tr → Nat × Nat → Q) : List Pq := fm (fun z => fm (fun p => [pq L σ z p]) pl3) (sts3 L)

/-- the time plaquettes -/
def Ts (L : Tr) : List (Nat × Nat × Nat) := fm (fun z => fm (fun μ => [(li L z μ, si L z, si L (up3 L z μ))]) (rg 3)) (sts3 L)

theorem ps_mem (L : Tr) (σ : Tr → Nat × Nat → Q) (e : Pq) (h : e ∈ Ps L σ) : ∃ z p, In L z ∧ p ∈ pl3 ∧ e = pq L σ z p := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨p, hp, h⟩ := mem_fm _ _ _ h
  cases h with
  | head => exact ⟨z, p, sts3_in L z hz, hp, rfl⟩
  | tail _ h' => nomatch h'

theorem ps_lt (L : Tr) (σ : Tr → Nat × Nat → Q) (e : Pq) (h : e ∈ Ps L σ) : Lt (L.1 * L.2.1 * L.2.2 * 3) e := by
  obtain ⟨z, p, hz, hp, e1⟩ := ps_mem L σ e h
  have b : p.1 < 3 ∧ p.2 < 3 := pl3_all (fun p => p.1 < 3 ∧ p.2 < 3) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p hp
  rw [e1]
  exact ⟨li_lt L _ _ hz b.1, li_lt L _ _ (up3_in L z hz _) b.2, li_lt L _ _ (up3_in L z hz _) b.1, li_lt L _ _ hz b.2⟩

theorem ts_lt (L : Tr) (τ : Nat × Nat × Nat) (h : τ ∈ Ts L) : τ.1 < L.1 * L.2.1 * L.2.2 * 3 ∧ τ.2.1 < L.1 * L.2.1 * L.2.2 ∧ τ.2.2 < L.1 * L.2.1 * L.2.2 := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨μ, hμ, h⟩ := mem_fm _ _ _ h
  have a := sts3_in L z hz
  cases h with
  | head => exact ⟨li_lt L _ _ a (rg_lt _ _ hμ), si_lt L _ a, si_lt L _ (up3_in L z a μ)⟩
  | tail _ h' => nomatch h'

/-! ## the flux through the plane (0, 3) -/

/-- the links (z, 0) with first coordinate 0 -/
def ef (L : Tr) (d : Nat) : Bool := Nat.blt d (L.1 * L.2.1 * L.2.2 * 3) && (Nat.beq (dm 3 d).2 0 && Nat.beq (dm L.2.1 (dm L.2.2 (dm 3 d).1).1).1 0)

theorem ef_su (L : Tr) : Su (L.1 * L.2.1 * L.2.2 * 3) (ef L) := fun d h => by
  unfold ef
  rw [HaarSwap.blt_f h]
  rfl

theorem ef_val (L : Tr) (z : Tr) (μ : Nat) (h : In L z) (hμ : μ < 3) : ef L (li L z μ) = (Nat.beq μ 0 && Nat.beq z.1 0) := by
  unfold ef
  rw [HaarSwap.blt_t (li_lt L z μ h hμ)]
  unfold li
  rw [dm_eq 3 _ μ hμ]
  show (true && (Nat.beq μ 0 && Nat.beq (dm L.2.1 (dm L.2.2 ((z.1 * L.2.1 + z.2.1) * L.2.2 + z.2.2)).1).1 0)) = _
  rw [dm_eq L.2.2 _ _ h.2.2]
  show (true && (Nat.beq μ 0 && Nat.beq (dm L.2.1 (z.1 * L.2.1 + z.2.1)).1 0)) = _
  rw [dm_eq L.2.1 _ _ h.2.1]
  rfl

/-- **ef has no flux through the spatial plaquettes** -/
theorem ef_flat (L : Tr) (σ : Tr → Nat × Nat → Q) : Flat (ef L) (Ps L σ) := fun e he => by
  obtain ⟨z, p, hz, hp, e1⟩ := ps_mem L σ e he
  rw [e1]
  revert p
  intro p hp _
  refine pl3_all (fun p => ratR.mul (ratR.mul (ratR.mul (sgB (ef L (li L z p.1))) (sgB (ef L (li L (up3 L z p.1) p.2)))) (sgB (ef L (li L (up3 L z p.2) p.1)))) (sgB (ef L (li L z p.2))) = ratR.one) ?_ ?_ ?_ p hp
  · show ratR.mul (ratR.mul (ratR.mul (sgB (ef L (li L z 0))) (sgB (ef L (li L (up3 L z 0) 1)))) (sgB (ef L (li L (up3 L z 1) 0)))) (sgB (ef L (li L z 1))) = ratR.one
    rw [ef_val L z 0 hz (by decide), ef_val L _ 1 (up3_in L z hz 0) (by decide), ef_val L _ 0 (up3_in L z hz 1) (by decide), ef_val L z 1 hz (by decide)]
    show ratR.mul (ratR.mul (ratR.mul (sgB (Nat.beq z.1 0)) ratR.one) (sgB (Nat.beq z.1 0))) ratR.one = ratR.one
    refine Eq.trans ?_ (sg2 (Nat.beq z.1 0))
    generalize sgB (Nat.beq z.1 0) = s
    lib_ring
  · show ratR.mul (ratR.mul (ratR.mul (sgB (ef L (li L z 0))) (sgB (ef L (li L (up3 L z 0) 2)))) (sgB (ef L (li L (up3 L z 2) 0)))) (sgB (ef L (li L z 2))) = ratR.one
    rw [ef_val L z 0 hz (by decide), ef_val L _ 2 (up3_in L z hz 0) (by decide), ef_val L _ 0 (up3_in L z hz 2) (by decide), ef_val L z 2 hz (by decide)]
    show ratR.mul (ratR.mul (ratR.mul (sgB (Nat.beq z.1 0)) ratR.one) (sgB (Nat.beq z.1 0))) ratR.one = ratR.one
    refine Eq.trans ?_ (sg2 (Nat.beq z.1 0))
    generalize sgB (Nat.beq z.1 0) = s
    lib_ring
  · show ratR.mul (ratR.mul (ratR.mul (sgB (ef L (li L z 1))) (sgB (ef L (li L (up3 L z 1) 2)))) (sgB (ef L (li L (up3 L z 2) 1)))) (sgB (ef L (li L z 2))) = ratR.one
    rw [ef_val L z 1 hz (by decide), ef_val L _ 2 (up3_in L z hz 1) (by decide), ef_val L _ 1 (up3_in L z hz 2) (by decide), ef_val L z 2 hz (by decide)]
    show ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ratR.one = ratR.one
    lib_ring

/-! ## the box -/

/-- the kernel of one time step of the box, truncated at the order N; g = β/2 -/
def kerB (L : Tr) (N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) : MP := ker (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L)

/-- the partition function of T + 2 time steps plus s times the one with the flux through the plane (0, 3) -/
def ZB (L : Tr) (N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (s : Q) (T : Nat) : Q := Zs (L.1 * L.2.1 * L.2.2 * 3) (kerB L N g σ) (Uk (L.1 * L.2.1 * L.2.2 * 3) (ef L) (kerB L N g σ)) s T

/-- **both flux sectors of the box**, with no constant depending on L or T -/
theorem box_conv (L : Tr) (N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (s : Q) (hs : ratR.mul s s = ratR.one) (n m : Nat) :
    ratO.le ratR.zero (ZB L N g σ s (n + n)) ∧
      ratO.le (ratR.mul (ZB L N g σ s (n + m)) (ZB L N g σ s (n + m))) (ratR.mul (ZB L N g σ s (n + n)) (ZB L N g σ s (m + m))) :=
  ker_conv (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) (ef L) (ef_su L) (ef_flat L σ) s hs n m

end BoxKer

#print axioms BoxKer.ps_lt
#print axioms BoxKer.ts_lt
#print axioms BoxKer.ef_val
#print axioms BoxKer.ef_flat
#print axioms BoxKer.box_conv
