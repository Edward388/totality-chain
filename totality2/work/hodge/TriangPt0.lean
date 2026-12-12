/-
  hodge/TriangPt0.lean — T41 goal HC-T1b: TriangNN in ℙ⁰. A point z of X ⊂ ℙ⁰ is triangulated by one vertex with the
  constant simplex z (all nonzero vectors of ℂ¹ span the same line, so every point of X is at angle 0 from z), and an
  empty X by the empty complex; the double negation of "X has a point or not" gives ¬¬∃ T for every X ⊂ ℙ⁰.
    sub_self_q, gsub_self, gnorm2_zero, zero_add_q, le_zero_of_nn, nn_of_pos      rational facts (ratR, ratPos)
    distc_self, closeL_self, angle1, ins0, len1                                         the clauses of IsTriang for one point
    ptT, triang_pt, triang_nn0
  Lean 4 core plus hodge/TriangNil, lib/RatField.
-/
import hodge.TriangNil
import lib.RatField

namespace TriangPt0
open Open.HodgeF LibRat Open.RQ TriangNil

theorem sub_self_q (x : Q) : addQ x (negQ x) = zeroQ := by
  show ratR.add x (ratR.neg x) = ratR.zero
  lib_ring

theorem zero_add_q (x : Q) : addQ zeroQ x = x := by
  show ratR.add ratR.zero x = x
  lib_ring

theorem gsub_self (a : GQ) : gsub a a = gzero := by
  show (addQ a.1 (negQ a.1), addQ a.2 (negQ a.2)) = (zeroQ, zeroQ)
  rw [sub_self_q, sub_self_q]

theorem gnorm2_zero : gnorm2 gzero = zeroQ := by
  show ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.zero ratR.zero) = ratR.zero
  lib_ring

theorem le_zero_of_nn {y : Q} (h : ratPos.nn y) : leQ zeroQ y := by
  obtain ⟨n, hn⟩ := h
  have z1 : zeroQ.num = 0 := rfl
  have z2 : zeroQ.den = 1 := rfl
  show zeroQ.num * Int.ofNat y.den ≤ y.num * Int.ofNat zeroQ.den
  rw [z1, z2, hn]
  have e : Int.ofNat n * Int.ofNat 1 - 0 * Int.ofNat y.den = Int.ofNat n := by lib_int
  show Int.NonNeg (Int.ofNat n * Int.ofNat 1 - 0 * Int.ofNat y.den)
  rw [e]
  exact Int.NonNeg.mk n

theorem nn_of_pos (x : Q) (h : PosQ x) : ratPos.nn x := by
  have h' : 0 < x.num := h
  show ∃ n, x.num = Int.ofNat n
  match hx : x.num, h' with
  | .ofNat k, _ => exact ⟨k, rfl⟩
  | .negSucc k, h'' => exact absurd h'' (by intro h3; cases h3)

theorem nn_g (a : GQ) : ratPos.nn (gnorm2 a) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

theorem distc_self (c : CR) (e : Q) : DistC c c e := fun _ _ => ⟨0, fun n _ => by
  show leQ (gnorm2 (gsub (c n) (c n))) (mulQ (addQ e _) (addQ e _))
  rw [gsub_self, gnorm2_zero]
  exact le_zero_of_nn (ratPos.nn_sq _)⟩

theorem closeL_self (s : List Q) (δ : Q) (hδ : PosQ δ) : CloseL s s δ := fun i _ => by
  show leQ (absQ (addQ (nthD s i zeroQ) (negQ (nthD s i zeroQ)))) δ
  rw [sub_self_q]
  have a0 : absQ zeroQ = zeroQ := rfl
  rw [a0]
  exact le_zero_of_nn (nn_of_pos δ hδ)

/-- two vectors of ℂ¹ make angle 0 at every approximation -/
theorem angle1 (a b : GQ) (e : Q) : AngleLeN [a] [b] e := by
  show leQ (addQ zeroQ (gnorm2 (gsub (gmul a b) (gmul a b))))
    (mulQ (mulQ e e) (mulQ (addQ zeroQ (gnorm2 a)) (addQ zeroQ (gnorm2 b))))
  rw [gsub_self, gnorm2_zero, zero_add_q, zero_add_q, zero_add_q]
  exact le_zero_of_nn (ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_mul _ _ (nn_g a) (nn_g b)))

theorem ins0 : InSimplex 0 [] :=
  ⟨rfl, ⟨fun _ hx => (nomatch hx), le_zero_of_nn (y := oneQ) ⟨1, rfl⟩⟩⟩

theorem nil_of_ins0 {t : List Q} (h : InSimplex 0 t) : t = [] := by
  match t, h with
  | [], _ => rfl
  | _ :: _, h => exact Nat.noConfusion h.1

theorem mem1 {s : Simp} (h : s ∈ [[0]]) : s = [0] := by
  cases h with
  | head => rfl
  | tail _ h => exact nomatch h

theorem not_two_le_one (h : 2 ≤ 1) : False := Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)

/-- One vertex, the constant simplex z. -/
def ptT (z : List CR) : Triang := ⟨[[0]], 1, fun _ => ⟨0, fun _ => z, fun _ _ => z⟩⟩

/-- the constant simplex at z is C¹ -/
theorem pt_smooth (eqs : List CPoly) (z : List CR) (hz : PtX 0 eqs z) :
    IsSmooth 0 ⟨0, fun _ => z, fun _ _ => z⟩ :=
    ⟨⟨fun _ _ => ⟨hz.1, hz.2.1⟩, fun e he => ⟨e, he, fun _ _ _ _ _ => ⟨rfl, fun _ _ => distc_self _ e⟩⟩⟩,
     fun b hb => absurd hb (Nat.not_lt_zero b),
     fun e he => ⟨e, he, fun _ b _ hb => absurd hb (Nat.not_lt_zero b)⟩⟩

theorem pt_c0a (z : List CR) :
    ∀ s, s ∈ (ptT z).K → s ≠ [] ∧ Incr s := by
    intro s hs
    rw [mem1 hs]
    exact ⟨fun h => (nomatch h), trivial⟩

theorem pt_c0b (z : List CR) :
    ∀ s, s ∈ (ptT z).K → ∀ i, i < s.length → 2 ≤ s.length → eraseAt s i ∈ (ptT z).K := by
    intro s hs i _ h2
    rw [mem1 hs] at h2
    exact (not_two_le_one h2).elim

theorem pt_c1 (z : List CR) :
    ∀ s, s ∈ (ptT z).K → ∀ v, v ∈ s → v < (ptT z).V := by
    intro s hs v hv
    rw [mem1 hs] at hv
    cases hv with
    | head => exact Nat.zero_lt_one
    | tail _ h => exact nomatch h

theorem pt_c2 (eqs : List CPoly) (z : List CR) (hz : PtX 0 eqs z) :
    ∀ s, s ∈ (ptT z).K → ((ptT z).sig s).d + 1 = s.length ∧ IsSmooth 0 ((ptT z).sig s) ∧ ∀ t, InSimplex ((ptT z).sig s).d t → PtX 0 eqs (((ptT z).sig s).map t) := by
    intro s hs
    rw [mem1 hs]
    exact ⟨rfl, (pt_smooth eqs z hz), fun _ _ => hz⟩

theorem pt_c3 (z : List CR) :
    ∀ s, s ∈ (ptT z).K → 2 ≤ s.length → ∀ i, i < s.length → ∀ u, InSimplex (((ptT z).sig s).d - 1) u → SameLine (((ptT z).sig (eraseAt s i)).map u) (((ptT z).sig s).map (faceIncl i u)) := by
    intro s hs h2
    rw [mem1 hs] at h2
    exact (not_two_le_one h2).elim

theorem len1 : ∀ (z : List CR), z.length = 1 → ∃ c, z = [c]
  | [], h => Nat.noConfusion h
  | [c], _ => ⟨c, rfl⟩
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)

/-- every point z' of X is at angle 0 from z (the length cases split by hand: a dependent match on the length proof pulls propext) -/
theorem pt_c4 (eqs : List CPoly) (z : List CR) (hz : PtX 0 eqs z) :
    ∀ z', PtX 0 eqs z' → ∀ e, PosQ e → ∃ s t, s ∈ (ptT z).K ∧ InSimplex ((ptT z).sig s).d t ∧ AngleLe z' (((ptT z).sig s).map t) e := by
    intro z' hz' e _
    obtain ⟨c', rfl⟩ := len1 z' hz'.1
    obtain ⟨c, rfl⟩ := len1 z hz.1
    exact ⟨[0], [], List.Mem.head _, ins0, fun η _ => ⟨0, fun n _ => angle1 (c' n) (c n) (addQ e η)⟩⟩

theorem pt_c5 (z : List CR) :
    ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ (ptT z).K → s' ∈ (ptT z).K → InSimplex ((ptT z).sig s).d t → InSimplex ((ptT z).sig s').d t' → AngleLe (((ptT z).sig s).map t) (((ptT z).sig s').map t') δ → CloseL (kPoint (ptT z).V s t) (kPoint (ptT z).V s' t') e := by
    intro e he
    refine ⟨e, he, fun s s' t t' hs hs' ht ht' _ => ?_⟩
    rw [mem1 hs, mem1 hs', nil_of_ins0 ht, nil_of_ins0 ht']
    exact closeL_self _ e he

/-- **A point of X ⊂ ℙ⁰ is a triangulation of X.** -/
theorem triang_pt (eqs : List CPoly) (z : List CR) (hz : PtX 0 eqs z) : IsTriang 0 eqs (ptT z) :=
  ⟨⟨pt_c0a z, pt_c0b z⟩, pt_c1 z, pt_c2 eqs z hz, pt_c3 z, pt_c4 eqs z hz, pt_c5 z⟩

/-- **TriangNN in ℙ⁰: no X ⊂ ℙ⁰ is without a triangulation.** -/
theorem triang_nn0 (eqs : List CPoly) : ¬ ¬ ∃ T : Triang, IsTriang 0 eqs T :=
  fun k => k ⟨nilT, triang_nil 0 eqs (fun z hz => k ⟨ptT z, triang_pt eqs z hz⟩)⟩

end TriangPt0

#print axioms TriangPt0.sub_self_q
#print axioms TriangPt0.zero_add_q
#print axioms TriangPt0.gsub_self
#print axioms TriangPt0.gnorm2_zero
#print axioms TriangPt0.le_zero_of_nn
#print axioms TriangPt0.nn_of_pos
#print axioms TriangPt0.nn_g
#print axioms TriangPt0.distc_self
#print axioms TriangPt0.closeL_self
#print axioms TriangPt0.angle1
#print axioms TriangPt0.ins0
#print axioms TriangPt0.nil_of_ins0
#print axioms TriangPt0.mem1
#print axioms TriangPt0.not_two_le_one
#print axioms TriangPt0.pt_smooth
#print axioms TriangPt0.pt_c0a
#print axioms TriangPt0.pt_c0b
#print axioms TriangPt0.pt_c1
#print axioms TriangPt0.pt_c2
#print axioms TriangPt0.pt_c3
#print axioms TriangPt0.len1
#print axioms TriangPt0.pt_c4
#print axioms TriangPt0.pt_c5
#print axioms TriangPt0.triang_pt
#print axioms TriangPt0.triang_nn0
