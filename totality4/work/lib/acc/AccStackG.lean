/-
  lib/acc/AccStackG.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 215 (stacking modulo any
  prime, for moduli with several prime factors): the block stacking of lib/acc/AccTBMulti.stackK for an arbitrary
  modulus m, given a Chevalley–Warning step CZ m d c (k functions of cube degree d modulo m vanishing at the empty
  set have a common nonempty zero inside any R with k·c < |R|). CZ 2 d d is lib/acc/AccCWSys.cz (cz2); for a
  prime p = k + 1, CZ p d (k·d) holds (czp): a finite search over the subsets of R, and if no common zero exists,
  lib/acc/AccTBModP.norp_multi bounds |R| — no excluded middle.
    CZ, cz2, allz, allz_true, allz_false, czp, InvG, stepG, stackG, inv0G
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB2p2

namespace LibAccStackG
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccCubeProj LibAccCWSys
open LibAccTBStack LibAccTBMulti LibAccRamseyD LibAccDeg2Ramsey LibAccTBModP LibAccTBFail LibAccRamseyEH LibAccDegDFail

/-- a Chevalley–Warning step modulo m: cube degree d, cost c per function. -/
def CZ (m d c : Nat) : Prop :=
  ∀ (R : List Nat) (hs : List (List Nat → Nat)), (∀ h, h ∈ hs → CD m R d h) → (∀ h, h ∈ hs → md m (h []) = 0) →
    hs.length * c < R.length → ∃ Y, Y ∈ pw R ∧ Y ≠ [] ∧ ∀ h, h ∈ hs → md m (h Y) = 0

theorem cz2 (d : Nat) : CZ 2 d d := fun R hs hcd h0 hlen => cz R d hs hcd h0 hlen

/-- all functions vanish modulo m at Y. -/
def allz (m : Nat) (Y : List Nat) : List (List Nat → Nat) → Bool
  | [] => true
  | h :: hs => Nat.beq (md m (h Y)) 0 && allz m Y hs

theorem allz_true (m : Nat) (Y : List Nat) : ∀ hs : List (List Nat → Nat), allz m Y hs = true →
    ∀ h, h ∈ hs → md m (h Y) = 0
  | [], _, _, hh => nomatch hh
  | g :: hs, e, h, hh => by
    have e' : (Nat.beq (md m (g Y)) 0 && allz m Y hs) = true := e
    match e1 : Nat.beq (md m (g Y)) 0, e2 : allz m Y hs with
    | true, true =>
      match hh with
      | List.Mem.head _ => exact Nat.eq_of_beq_eq_true e1
      | List.Mem.tail _ hh' => exact allz_true m Y hs e2 h hh'
    | true, false => rw [e1, e2] at e'; exact Bool.noConfusion e'
    | false, _ => rw [e1] at e'; exact Bool.noConfusion e'

theorem allz_false (m : Nat) (Y : List Nat) : ∀ hs : List (List Nat → Nat), allz m Y hs = false →
    ∃ h, h ∈ hs ∧ md m (h Y) ≠ 0
  | [], e => Bool.noConfusion e
  | g :: hs, e => by
    have e' : (Nat.beq (md m (g Y)) 0 && allz m Y hs) = false := e
    match e1 : Nat.beq (md m (g Y)) 0, e2 : allz m Y hs with
    | true, true => rw [e1, e2] at e'; exact Bool.noConfusion e'
    | true, false =>
      obtain ⟨h, hh, hne⟩ := allz_false m Y hs e2
      exact ⟨h, List.Mem.tail _ hh, hne⟩
    | false, _ =>
      refine ⟨g, List.Mem.head _, fun z => ?_⟩
      rw [z] at e1; exact Bool.noConfusion e1

/-- **Chevalley–Warning modulo a prime p = k + 1, by finite search.** -/
theorem czp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (d : Nat) : CZ (k + 1) d (k * d) := by
  intro R hs hcd h0 hlen
  match e : srch (fun Y => nz' Y && allz (k + 1) Y hs) (pw R) with
  | some Y =>
    obtain ⟨hm, hq⟩ := srch_some _ Y _ e
    match Y, hm, hq with
    | [], _, hq => exact Bool.noConfusion hq
    | y :: Y', hm, hq =>
      have ha : allz (k + 1) (y :: Y') hs = true := hq
      exact ⟨y :: Y', hm, List.cons_ne_nil y Y', allz_true _ _ hs ha⟩
  | none =>
    have hall := srch_none _ _ e
    have H1 : ∀ Y, Y ∈ pw R → Y ≠ [] → ∃ h, h ∈ hs ∧ md (k + 1) (h Y) ≠ 0 := by
      intro Y hY hne
      match Y, hY, hne with
      | [], _, hne => exact absurd rfl hne
      | y :: Y', hY, _ => exact allz_false _ _ hs (hall (y :: Y') hY)
    exact absurd (norp_multi k hk hp hs d R hcd h0 H1) (Nat.not_le_of_gt hlen)

/-- the stacking invariant modulo m. -/
def InvG (m : Nat) (Ps : List (List Nat → Nat)) (G : List Nat) (Bf : Nat → List Nat) (i : Nat) (Pre V : List Nat) : Prop :=
  G = Pre ++ V ∧ (∀ T, T ∈ pw (up 0 i) → SubL (un Bf T) Pre ∧ ∀ P, P ∈ Ps → md m (P (un Bf T)) = 0) ∧
    (∀ j, j < i → Bf j ≠ [])

theorem stepG (m d c : Nat) (hm : 0 < m) (hZ : CZ m d c) (Ps : List (List Nat → Nat)) (G : List Nat)
    (hG : ∀ P, P ∈ Ps → CD m G d P) (Bf : Nat → List Nat) (i : Nat) (Pre V : List Nat) (hI : InvG m Ps G Bf i Pre V)
    (hV : 2 ^ i * (Ps.length * c) + 1 ≤ V.length) :
    ∃ Bf' Pre' V', InvG m Ps G Bf' (i + 1) Pre' V' ∧ V'.length + (2 ^ i * (Ps.length * c) + 1) = V.length := by
  obtain ⟨eG, hT, hne⟩ := hI
  have eV : tk (2 ^ i * (Ps.length * c) + 1) V ++ dp (2 ^ i * (Ps.length * c) + 1) V = V := tk_dp _ V
  have hR : (tk (2 ^ i * (Ps.length * c) + 1) V).length = 2 ^ i * (Ps.length * c) + 1 := len_tk _ V hV
  generalize tk (2 ^ i * (Ps.length * c) + 1) V = R at eV hR
  generalize dp (2 ^ i * (Ps.length * c) + 1) V = V' at eV
  have hRV : SubL R V := by rw [← eV]; exact subl_app V' R R (subl_nil R)
  have hsl : (allF Bf (pw (up 0 i)) Ps).length * c < R.length := by
    rw [hR, len_allF, lenpw, len_up]
    have e : Ps.length * 2 ^ i * c = 2 ^ i * (Ps.length * c) := by
      generalize 2 ^ i = q; generalize Ps.length = p; lib_nat
    rw [e]; exact Nat.lt_succ_self _
  have hcd : ∀ h, h ∈ allF Bf (pw (up 0 i)) Ps → CD m R d h := by
    intro h hh
    obtain ⟨P, T, hP, hTm, e⟩ := mem_allF Bf _ Ps h hh
    rw [e]
    have sub : SubL (un Bf T ++ R) G := by rw [eG]; exact subl_app2 Pre (un Bf T) V R (hT T hTm).1 hRV
    exact CD_shift hm (un Bf T) R d P (CD_sub G _ d P sub (hG P hP))
  have h0 : ∀ h, h ∈ allF Bf (pw (up 0 i)) Ps → md m (h []) = 0 := by
    intro h hh
    obtain ⟨P, T, hP, hTm, e⟩ := mem_allF Bf _ Ps h hh
    rw [e]
    show md m (P (un Bf T ++ [])) = 0
    rw [app_nil]; exact (hT T hTm).2 P hP
  obtain ⟨C, hC, hCne, hCz⟩ := hZ R _ hcd h0 hsl
  refine ⟨upd Bf i C, Pre ++ R, V', ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [eG, ← eV, app_assoc]
  · intro T' hT'
    rw [up_snoc, Nat.zero_add] at hT'
    have lt_of : ∀ T, SubL T (up 0 i) → ∀ j, j ∈ T → j < i := fun T hs j hj =>
      Nat.lt_of_lt_of_le (mem_up j i 0 (mem_of_subl j T _ hs hj)).2 (Nat.le_of_eq (Nat.zero_add i))
    match subl_snoc i T' (up 0 i) (pw_subl _ T' hT') with
    | Or.inl hs1 =>
      rw [un_upd Bf i C T' (lt_of T' hs1)]
      have t := hT T' (subl_pw _ T' hs1)
      exact ⟨subl_app R _ Pre t.1, t.2⟩
    | Or.inr ⟨T'', e, hs2⟩ =>
      rw [e, un_snoc, un_upd Bf i C T'' (lt_of T'' hs2), upd_self]
      have t := hT T'' (subl_pw _ T'' hs2)
      exact ⟨subl_app2 Pre (un Bf T'') R C t.1 (pw_subl R C hC),
        fun P hP => hCz _ (allF_mem Bf _ T'' (subl_pw _ T'' hs2) Ps P hP)⟩
  · intro j hj
    match Nat.lt_or_ge j i with
    | Or.inl hl => rw [upd_lt Bf i C j hl]; exact hne j hl
    | Or.inr hg =>
      have e : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [e, upd_self]; exact hCne
  · rw [← eV, len_app, hR]; exact Nat.add_comm _ _

theorem stackG (m d c : Nat) (hm : 0 < m) (hZ : CZ m d c) (Ps : List (List Nat → Nat)) (G : List Nat)
    (hG : ∀ P, P ∈ Ps → CD m G d P) :
    ∀ (k i : Nat) (Bf : Nat → List Nat) (Pre V : List Nat), InvG m Ps G Bf i Pre V → need (Ps.length * c) k i ≤ V.length →
    ∃ Bf' Pre' V', InvG m Ps G Bf' (i + k) Pre' V'
  | 0, _, Bf, Pre, V, hI, _ => ⟨Bf, Pre, V, hI⟩
  | k + 1, i, Bf, Pre, V, hI, hn => by
    obtain ⟨Bf1, Pre1, V1, hI1, hl⟩ := stepG m d c hm hZ Ps G hG Bf i Pre V hI (Nat.le_trans (Nat.le_add_right _ _) hn)
    have h' : need (Ps.length * c) k (i + 1) ≤ V1.length :=
      cancel (2 ^ i * (Ps.length * c) + 1) _ _ (by rw [hl]; exact hn)
    obtain ⟨Bf2, Pre2, V2, hI2⟩ := stackG m d c hm hZ Ps G hG k (i + 1) Bf1 Pre1 V1 hI1 h'
    have e : i + 1 + k = i + (k + 1) := Nat.succ_add i k
    exact ⟨Bf2, Pre2, V2, e ▸ hI2⟩

theorem inv0G (m : Nat) (Ps : List (List Nat → Nat)) (G : List Nat) (h0 : ∀ P, P ∈ Ps → md m (P []) = 0) :
    InvG m Ps G (fun _ => []) 0 [] G := by
  refine ⟨rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  intro T hT
  match T, hT with
  | [], _ => exact ⟨trivial, h0⟩
  | _ :: _, h => exact nomatch h

end LibAccStackG

#print axioms LibAccStackG.cz2
#print axioms LibAccStackG.allz_true
#print axioms LibAccStackG.allz_false
#print axioms LibAccStackG.czp
#print axioms LibAccStackG.stepG
#print axioms LibAccStackG.stackG
#print axioms LibAccStackG.inv0G
