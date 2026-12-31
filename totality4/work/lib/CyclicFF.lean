/-
  lib/CyclicFF.lean — T46 shared library, cycle 321 (G7-2): the multiplicative group of a finite field is cyclic.

  Finite field data (LibFFSum), q − 1 = n + 1:
    castN_int        castN intR k = k
    psi_sum          d ∣ q − 1 ⇒ Σ_{c ∣ d} ψ(c) = d,   ψ(c) = #{x : ord x = c}
    psi_eq_phi       d ∣ q − 1 ⇒ ψ(d) = φ(d)              (Möbius inversion over ℤ)
    generator        ∃ g, ord g = q − 1                     (ψ(q−1) = φ(q−1) ≥ 1)
  Lean 4 core only, no axioms.
-/
import lib.OrdCountFF
import lib.PhiMobius

namespace LibCyclicFF
open DetChain LibRing LibSum LibSemi LibDist LibPoly LibLegSum LibOrdCount LibDivs LibMobius LibMobiusInv LibFFSum

theorem castN_int : ∀ k : Nat, castN LibInt.intR k = Int.ofNat k
  | 0 => rfl
  | k + 1 => by
    show Int.add 1 (castN LibInt.intR k) = Int.ofNat (k + 1)
    rw [castN_int k]
    show Int.ofNat (1 + k) = Int.ofNat (k + 1)
    rw [Nat.add_comm]

theorem castN_lsum_int (f : Nat → Nat) (l : List Nat) :
    castN LibInt.intR (LibGaussPhi.lsum f l) = sum (toSemi LibInt.intR) (fun x => castN LibInt.intR (f x)) l :=
  LibPhiMobius.castN_lsum LibInt.intR f l

theorem lsum_eq_sum (f : Nat → Nat) : ∀ l : List Nat, LibGaussPhi.lsum f l = sum natS f l
  | [] => rfl
  | a :: l => by show f a + LibGaussPhi.lsum f l = f a + sum natS f l; rw [lsum_eq_sum f l]

variable {R : Type} [DecidableEq R] (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els)
  (hall : ∀ x, x ∈ els) (n : Nat) (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

def psi (c : Nat) : Nat := (filt (fun x => ordG K x c) els).length

include hK h10 hd hall hlen hfer in
theorem psi_sum (d : Nat) (hd0 : 0 < d) (hdN : d ∣ n + 1) : sum natS (psi K els) (divs d) = d := by
  obtain ⟨t, ht⟩ := hdN
  obtain ⟨d', hd'⟩ := LibNatSub.le_ex hd0
  have ht0 : 0 < t := by
    cases t with
    | zero => rw [show d * 0 = 0 by lib_nat] at ht; exact absurd ht (fun e => Nat.noConfusion e)
    | succ t' => exact Nat.zero_lt_succ t'
  obtain ⟨t', ht'⟩ := LibNatSub.le_ex ht0
  unfold psi
  rw [count_by_order K els d hd0]
  have := LibRootsCount.roots_count K hK h10 els hd hall n hlen hfer t' d'
    (by rw [ht, hd', ht']; lib_nat)
  rw [hd', show 1 + d' = d' + 1 by lib_nat]; exact this

include hK h10 hd hall hlen hfer in
/-- **ψ(d) = φ(d).** -/
theorem psi_eq_phi (d : Nat) (hd0 : 0 < d) (hdN : d ∣ n + 1) : psi K els d = LibPhi.phi d := by
  have key : castN LibInt.intR (psi K els d) = castN LibInt.intR (LibPhi.phi d) := by
    rw [LibPhiMobius.phi_mobius LibInt.intR d hd0, ← mobius_inv LibInt.intR d hd0 (fun e => castN LibInt.intR (psi K els e))]
    apply sum_ext_mem (toSemi LibInt.intR); intro c hc
    have hc0 := pos_of_mem hc
    have hcd := (mem_divs hc).2
    have hq := LibDivSum.cof_spec hc0 hcd
    have hq0 := LibDivSum.cof_pos hd0 hc0 hcd
    have hqN : LibDivSum.cof d c ∣ n + 1 := LibMobiusInv.dvd_trans' (LibDivSum.cof_dvd hc0 hcd) hdN
    congr 1
    rw [← castN_lsum_int, lsum_eq_sum, psi_sum K hK h10 els hd hall n hlen hfer _ hq0 hqN]
  rw [castN_int, castN_int] at key
  exact Int.ofNat.inj key

theorem cnt_mono (N : Nat) : ∀ a b, a ≤ b → LibPhi.cntUp N a ≤ LibPhi.cntUp N b := by
  intro a b h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem phi_pos {N : Nat} (hN : 1 ≤ N) : 1 ≤ LibPhi.phi N := by
  have h1 : LibPhi.cntUp N 1 = 1 := by
    show 0 + cond (Nat.beq (LibFastGcd.fgcd 1 N) 1) 1 0 = 1
    rw [LibGcd.dvd_one' (LibFastGcd.fgcd_dvd_left 1 N)]; rfl
  rw [← h1]; exact cnt_mono N 1 N hN

include hK h10 hd hall hlen hfer in
/-- **A generator exists.** -/
theorem generator : ∃ g, g ∈ els ∧ LibOrd.IsOrd (toSemi K) g (n + 1) := by
  have hpsi := psi_eq_phi K hK h10 els hd hall n hlen hfer (n + 1) (Nat.zero_lt_succ n) ⟨1, by lib_nat⟩
  have hpos := phi_pos (N := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  rw [← hpsi] at hpos
  unfold psi at hpos
  cases e : filt (fun x => ordG K x (n + 1)) els with
  | nil => rw [e] at hpos; exact absurd hpos (Nat.not_succ_le_zero 0)
  | cons g rest =>
    have hg : g ∈ filt (fun x => ordG K x (n + 1)) els := by rw [e]; exact .head _
    have := mem_filt hg
    exact ⟨g, this.1, (ordG_iff K (Nat.zero_lt_succ n)).1 this.2⟩

end LibCyclicFF

#print axioms LibCyclicFF.castN_int
#print axioms LibCyclicFF.psi_sum
#print axioms LibCyclicFF.psi_eq_phi
#print axioms LibCyclicFF.phi_pos
#print axioms LibCyclicFF.generator

#print axioms LibCyclicFF.castN_lsum_int
#print axioms LibCyclicFF.lsum_eq_sum
#print axioms LibCyclicFF.cnt_mono
