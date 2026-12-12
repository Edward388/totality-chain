/-
  ns/Kuhn22.lean — T37 goal NS-CN1c-3 (counting the boundary doors): for a Sperner labelling ℓ of {0, …, c+1}^(m+1)
  (ns/Kuhn18.Sperner) the doors fixed by the facet-neighbour map nb (boundary doors) and the doors of the top face
  {0, …, c+1}^m fixed by the switch sw for ℓ'(v) = ℓ(v ++ [c+1]) (fully labelled simplices of the face) are equally
  many: the downward map of ns/Kuhn20 and the upward map of ns/Kuhn21 are injective maps between the two lists
  (ns/Kuhn13.len_eq_inj).
    fixB_true, fixB_of     the Boolean fixed-point test
    tailL, dn, upm         the two maps
    top_shape              a boundary door is (b, m :: r, 0) with b_m + 1 = c + 1 (ns/Kuhn14.nb_fix, ns/Kuhn16.no_bottom,
                           ns/Kuhn17.top_dir)
    count_eq               the statement, as fixC counts
  Lean 4 core plus ns/Kuhn11, ns/Kuhn13, ns/Kuhn14, ns/Kuhn21. Proofs by hand.
-/
import ns.Kuhn11
import ns.Kuhn13
import ns.Kuhn14
import ns.Kuhn21

namespace Kuhn22
open InvPar Kuhn3 Kuhn4 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9 Kuhn10 Kuhn11 Kuhn13 Kuhn18 Kuhn19 Kuhn20 Kuhn21

theorem fixB_true (dec : DecidableEq Cfg) (τ : Cfg → Cfg) (x : Cfg) (h : fixB dec τ x = true) : τ x = x := by
  unfold fixB at h
  cases hd : dec (τ x) x with
  | isTrue e => exact e
  | isFalse _ =>
    rw [hd] at h
    exact Bool.noConfusion h

theorem fixB_of (dec : DecidableEq Cfg) (τ : Cfg → Cfg) (x : Cfg) (h : τ x = x) : fixB dec τ x = true := by
  unfold fixB
  cases hd : dec (τ x) x with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

/-- The tail of a list. -/
def tailL : List Nat → List Nat
  | [] => []
  | _ :: r => r

/-- The downward map of ns/Kuhn20. -/
def dn (c m : Nat) (ℓ : List Nat → Nat) (x : Cfg) : Cfg :=
  (initL x.1, tailL x.2.1, topI m (faceL (c + 1) ℓ x.1 (tailL x.2.1)))

/-- The upward map of ns/Kuhn21. -/
def upm (c m : Nat) (y : Cfg) : Cfg := (y.1 ++ [c], m :: y.2.1, 0)

/-- **The shape of a boundary door.** -/
theorem top_shape (c m : Nat) (ℓ : List Nat → Nat) (hS : Sperner (c + 1) (m + 1) ℓ) (x : Cfg)
    (hv : Valid (c + 1) (m + 1) x) (hd : isDoor (m + 1) ℓ x) (hf : nb (c + 1) x = x) :
    ∃ b r, x = (b, m :: r, 0) ∧ Nat.blt (atN b m + 1) (c + 1) = false := by
  match x, hv, hd, hf with
  | (b, ps, i), hv, hd, hf =>
    cases Kuhn14.nb_fix (c + 1) (m + 1) b ps i hv hf with
    | inl h =>
      obtain ⟨hi, hp⟩ := h
      cases hp with
      | inl hn =>
        have hl : ps.length = m + 1 := hv.2.2.2.1
        rw [hn] at hl
        exact Nat.noConfusion hl
      | inr hp =>
        obtain ⟨p, r, hps, hb⟩ := hp
        rw [hi, hps] at hv hd
        rw [hi, hps]
        have hpm : p = m := Kuhn17.top_dir (c + 1) m ℓ (fun v q hl hq ht => hS.2.2 v q hl hq ht) b p r hv hb hd
        rw [hpm] at hb
        rw [hpm]
        exact ⟨b, r, rfl, hb⟩
    | inr h =>
      obtain ⟨_, hil, h0⟩ := h
      have hin : i = m + 1 := hil.trans hv.2.2.2.1
      rw [hin] at hv hd
      exact absurd hd (Kuhn16.no_bottom (c + 1) (m + 1) ℓ (fun v q hl hq ht => hS.2.1 v q hl hq ht) b ps hv
        (Nat.succ_pos m) h0)

theorem init_eq (c m : Nat) (b : List Nat) (hb : b.length = m + 1) (hM : ∀ q, Nat.blt (atN b q) (c + 1) = true)
    (ht : Nat.blt (atN b m + 1) (c + 1) = false) : initL b ++ [c] = b := by
  obtain ⟨hs, hc, _⟩ := top_split (c + 1) m b hb hM ht
  have e : lastL b = c := Nat.succ.inj hc
  rw [← e]
  exact hs

/-- **Boundary doors and fully labelled face simplices are equally many.** -/
theorem count_eq (dec : DecidableEq Cfg) (c m : Nat) (ℓ : List Nat → Nat) (hS : Sperner (c + 1) (m + 1) ℓ) :
    fixC dec (nb (c + 1)) (doors (c + 1) (m + 1) ℓ)
      = fixC dec (sw (fun v => ℓ (v ++ [c + 1]))) (doors (c + 1) m (fun v => ℓ (v ++ [c + 1]))) := by
  rw [fixC_filter, fixC_filter]
  have hM : 0 < c + 1 := Nat.succ_pos c
  have hS' := face_sperner (c + 1) m ℓ hS
  -- members of the first list
  have memA : ∀ x, x ∈ filterL (fixB dec (nb (c + 1))) (doors (c + 1) (m + 1) ℓ) →
      ∃ b r, x = (b, m :: r, 0) ∧ Valid (c + 1) (m + 1) (b, m :: r, 0) ∧ isDoor (m + 1) ℓ (b, m :: r, 0)
        ∧ Nat.blt (atN b m + 1) (c + 1) = false := fun x hx => by
    have h1 := mem_filter (fixB dec (nb (c + 1))) hx
    have h2 := mem_doors (c + 1) (m + 1) hM ℓ x h1.1
    obtain ⟨b, r, hx', hb⟩ := top_shape c m ℓ hS x h2.1 h2.2 (fixB_true dec _ x h1.2)
    rw [hx'] at h2
    exact ⟨b, r, hx', h2.1, h2.2, hb⟩
  have memB : ∀ y, y ∈ filterL (fixB dec (sw (fun v => ℓ (v ++ [c + 1])))) (doors (c + 1) m (fun v => ℓ (v ++ [c + 1]))) →
      Valid (c + 1) m y ∧ isDoor m (fun v => ℓ (v ++ [c + 1])) y ∧ sw (fun v => ℓ (v ++ [c + 1])) y = y := fun y hy => by
    have h1 := mem_filter _ hy
    have h2 := mem_doors (c + 1) m hM _ y h1.1
    exact ⟨h2.1, h2.2, fixB_true dec _ y h1.2⟩
  apply len_eq_inj dec dec (dn c m ℓ) (upm c m)
  · exact nd_filter _ _ (nd_filter _ _ (nd_cfgs (c + 1) (m + 1)))
  · exact nd_filter _ _ (nd_filter _ _ (nd_cfgs (c + 1) m))
  · intro x hx
    obtain ⟨b, r, hx', hv, hd, hb⟩ := memA x hx
    rw [hx']
    have d := down (c + 1) m ℓ b r hv hb hd
    exact filter_mem _ (fixB_of dec _ _ d.2.2) (doors_mem' (c + 1) m _ _ d.1 d.2.1)
  · intro x y hx hy e
    obtain ⟨b, r, hx', hv, _, hb⟩ := memA x hx
    obtain ⟨b2, r2, hy', hv2, _, hb2⟩ := memA y hy
    rw [hx', hy'] at e
    have e1 : initL b = initL b2 := congrArg (fun z => z.1) e
    have e2 : r = r2 := congrArg (fun z => z.2.1) e
    rw [hx', hy', ← init_eq c m b hv.1 hv.2.1 hb, ← init_eq c m b2 hv2.1 hv2.2.1 hb2, e1, e2]
  · intro y hy
    obtain ⟨hv, hd, hs⟩ := memB y hy
    match y, hv, hd, hs with
    | (b, r, j), hv, hd, hs =>
      have u := up c m ℓ b r j hv (fun v hl => hS'.1 v hl) hd hs
      exact filter_mem _ (fixB_of dec _ _ u.2.2.1) (doors_mem' (c + 1) (m + 1) ℓ _ u.1 u.2.1)
  · intro x y hx hy e
    obtain ⟨hv, hd, hs⟩ := memB x hx
    obtain ⟨hv2, hd2, hs2⟩ := memB y hy
    match x, y, hv, hd, hs, hv2, hd2, hs2, e with
    | (b, r, j), (b2, r2, j2), hv, hd, hs, hv2, hd2, hs2, e =>
      have u := up c m ℓ b r j hv (fun v hl => hS'.1 v hl) hd hs
      have u2 := up c m ℓ b2 r2 j2 hv2 (fun v hl => hS'.1 v hl) hd2 hs2
      have eb : b ++ [c] = b2 ++ [c] := congrArg (fun z => z.1) e
      have er : m :: r = m :: r2 := congrArg (fun z => z.2.1) e
      have eb' : b = b2 := snoc_inj c b b2 eb
      have er' : r = r2 := (List.cons.inj er).2
      have ej : j = j2 := by
        rw [← u.2.2.2.2, ← u2.2.2.2.2, eb', er']
      rw [eb', er', ej]

end Kuhn22

#print axioms Kuhn22.fixB_true
#print axioms Kuhn22.fixB_of
#print axioms Kuhn22.tailL
#print axioms Kuhn22.dn
#print axioms Kuhn22.upm
#print axioms Kuhn22.top_shape
#print axioms Kuhn22.init_eq
#print axioms Kuhn22.count_eq
