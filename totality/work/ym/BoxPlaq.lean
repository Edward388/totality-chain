/-
  ym/BoxPlaq — T27, cycle 70 (link degree, step 5): the canonical plaquette list of the box n^(k+2).
    allLtB / allLtB_ok     Boolean coordinate bound
    inV n k μ ν            vertices v with v + e_μ, v + e_ν inside the box
    PB n d k               ⋃_{μ<ν<d} {plV v μ ν : v ∈ inV n k μ ν}
    mem_prs                pairs of prs d satisfy μ < ν < d
    PB_plaq                every member of PB is a valid box plaquette (isPlaq)
    witness                a nonzero entry i of a plaquette is the index of one of its four links
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PairSum

namespace BoxPlaq

open YMChain LatEnc LatList PlaqCert LoopCert CertIdx LoopDot PlaqDot AreaRT SparseDot DegIdx PairSum S2cFinal AnimalSum

def allLtB (n : Nat) : List Nat → Bool
  | [] => true
  | x :: v => Nat.ble (x + 1) n && allLtB n v

theorem allLtB_ok (n : Nat) : ∀ v, allLtB n v = true → allLt n v
  | [], _ => trivial
  | _ :: v, h => ⟨Box3Area.ble_le _ _ (AnimalTouch.and_l _ _ h), allLtB_ok n v (AnimalTouch.and_r _ _ h)⟩

def inV (n k μ ν : Nat) : List (List Nat) :=
  filt (fun v => allLtB n (shiftC v μ) && allLtB n (shiftC v ν)) (verts n (k + 2))

def PB (n d k : Nat) : List (List Nat) := bindL (prs d) (fun p => (inV n k p.1 p.2).map (fun v => plV n d k v p.1 p.2))

theorem mem_prs : ∀ (d : Nat) (p : Nat × Nat), memL p (prs d) → p.1 + 1 ≤ p.2 ∧ p.2 + 1 ≤ d
  | 0, _, h => absurd h id
  | d + 1, p, h => by
    rcases mem_append_inv _ _ _ h with e | e
    · have r := mem_prs d p e
      exact ⟨r.1, Nat.le_succ_of_le r.2⟩
    · obtain ⟨μ, hμ, ep⟩ := mem_map_inv _ p _ e
      rw [← ep]
      exact ⟨upto_lt d μ hμ, Nat.le_refl _⟩

/-- **Every member of the canonical list is a valid box plaquette.** -/
theorem PB_plaq (n d k : Nat) : ∀ q, memL q (PB n d k) → isPlaq n d k q := by
  intro q hq
  obtain ⟨p, hp, hq'⟩ := mem_bindL_inv _ q _ hq
  obtain ⟨v, hv, e⟩ := mem_map_inv _ q _ hq'
  have hr := mem_prs d p hp
  have hf := mem_filt_inv _ v _ hv
  have vv := verts_valid n (k + 2) v hf.1
  exact ⟨v, p.1, p.2, ⟨vv.1, vv.2, allLtB_ok n _ (AnimalTouch.and_l _ _ hf.2), allLtB_ok n _ (AnimalTouch.and_r _ _ hf.2),
    hr.1, hr.2⟩, e.symm⟩

theorem cntN_pos (i : Nat) : ∀ S : List Nat, cntN i S ≠ 0 → memL i S
  | [], h => absurd rfl h
  | s :: S, h => by
    by_cases hs : s = i
    · exact Or.inl hs.symm
    · have h' : (if s = i then 1 else 0) + cntN i S ≠ 0 := h
      rw [FiniteRecChain.ite_neg' _ _ hs, Nat.zero_add] at h'
      exact Or.inr (cntN_pos i S h')

/-- **A nonzero entry of a plaquette vector is the index of one of its four links.** -/
theorem witness (n d k : Nat) (v : List Nat) (μ ν i : Nat) (h : gt (plV n d k v μ ν) i ≠ 0) :
    ∃ ℓ, memL ℓ (plL v μ ν) ∧ enc n d ℓ = i := by
  rcases Nat.lt_or_ge i (Lt n d k) with hi | hi
  · have e := gt_indV (Lt n d k) 0 i ((plL v μ ν).map (enc n d)) hi
    rw [Nat.zero_add] at e
    have h' : gt (indV 0 (Lt n d k) ((plL v μ ν).map (enc n d))) i ≠ 0 := h
    rw [e] at h'
    obtain ⟨ℓ, hℓ, eℓ⟩ := mem_map_inv _ i _ (cntN_pos i _ h')
    exact ⟨ℓ, hℓ, eℓ⟩
  · exact absurd (gt_indV_out (Lt n d k) 0 i _ hi) h

end BoxPlaq

#print axioms BoxPlaq.allLtB
#print axioms BoxPlaq.allLtB_ok
#print axioms BoxPlaq.inV
#print axioms BoxPlaq.PB
#print axioms BoxPlaq.mem_prs
#print axioms BoxPlaq.PB_plaq
#print axioms BoxPlaq.cntN_pos
#print axioms BoxPlaq.witness
