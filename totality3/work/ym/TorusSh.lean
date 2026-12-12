/-
  ym/TorusSh — T45C-g1 step 41 (periodic box geometry, part 2): the unit shift of stmt/clay/WilsonG on the box.
  A coordinate a of the box is a = c − H with c < 2H (InB); the periodic step up H moves c to nxt H c (c + 1, or 0
  at the top), so it keeps the box and is injective.
    up_coord     a + H = c ⇒ up H a + H = nxt H c
    nxt_lt       c < 2H ⇒ nxt H c < 2H
    nxt_inj      nxt H c = nxt H d, c, d < 2H ⇒ c = d
    up_in        InB a ⇒ InB (up H a)
    up_inj       InB a, InB b, up H a = up H b ⇒ a = b
    sh_in        InBoxB z ⇒ InBoxB (z.sh H μ)
    sh_inj       InBoxB z, InBoxB z', z.sh H μ = z'.sh H μ ⇒ z = z'
    linkIdx_injB InBoxB z, InBoxB z', linkIdx (z, μ) = linkIdx (z', ν) ⇒ z = z' ∧ μ = ν
  Lean 4 core only, no axioms.
-/
import ym.TorusIdx
import lib.IntRing

namespace TorusSh

open Open.YangMills Open.YangMillsC TorusIdx

/-- a coordinate of the box: a = c − H with c < 2H -/
def InB (H : Nat) (a : Int) : Prop := ∃ c : Nat, c < 2 * H ∧ a + Int.ofNat H = Int.ofNat c

/-- the periodic successor on {0, ..., 2H − 1} -/
def nxt (H c : Nat) : Nat := if c + 1 = 2 * H then 0 else c + 1

theorem two_H (H : Nat) : Int.ofNat (2 * H) = Int.ofNat H + Int.ofNat H := by
  rw [Nat.two_mul]; rfl

theorem up_coord (H : Nat) (a : Int) (c : Nat) (e : a + Int.ofNat H = Int.ofNat c) :
    up H a + Int.ofNat H = Int.ofNat (nxt H c) := by
  unfold up nxt
  by_cases h : c + 1 = 2 * H
  · have ha : a + 1 = Int.ofNat H := by
      have e2 : Int.ofNat (c + 1) = Int.ofNat H + Int.ofNat H := by rw [h]; exact two_H H
      calc a + 1 = (a + Int.ofNat H) + 1 + (- Int.ofNat H) := by lib_int
        _ = Int.ofNat c + 1 + (- Int.ofNat H) := by rw [e]
        _ = Int.ofNat (c + 1) + (- Int.ofNat H) := rfl
        _ = (Int.ofNat H + Int.ofNat H) + (- Int.ofNat H) := by rw [e2]
        _ = Int.ofNat H := by lib_int
    rw [if_pos ha, if_pos h]
    show - Int.ofNat H + Int.ofNat H = 0
    lib_int
  · have ha : ¬ (a + 1 = Int.ofNat H) := fun ha => by
      have e3 : Int.ofNat (c + 1) = Int.ofNat (2 * H) := by
        rw [two_H]
        calc Int.ofNat (c + 1) = Int.ofNat c + 1 := rfl
          _ = (a + Int.ofNat H) + 1 := by rw [e]
          _ = (a + 1) + Int.ofNat H := by lib_int
          _ = Int.ofNat H + Int.ofNat H := by rw [ha]
      exact h (Int.ofNat.inj e3)
    rw [if_neg ha, if_neg h]
    calc a + 1 + Int.ofNat H = (a + Int.ofNat H) + 1 := by lib_int
      _ = Int.ofNat c + 1 := by rw [e]
      _ = Int.ofNat (c + 1) := rfl

theorem nxt_lt (H c : Nat) (hc : c < 2 * H) : nxt H c < 2 * H := by
  unfold nxt
  by_cases h : c + 1 = 2 * H
  · rw [if_pos h]; exact Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  · rw [if_neg h]; exact Nat.lt_of_le_of_ne hc h

theorem nxt_inj (H c d : Nat) (e : nxt H c = nxt H d) : c = d := by
  unfold nxt at e
  by_cases h1 : c + 1 = 2 * H
  · by_cases h2 : d + 1 = 2 * H
    · exact Nat.succ.inj (h1.trans h2.symm)
    · rw [if_pos h1, if_neg h2] at e; exact Nat.noConfusion e
  · by_cases h2 : d + 1 = 2 * H
    · rw [if_neg h1, if_pos h2] at e; exact Nat.noConfusion e
    · rw [if_neg h1, if_neg h2] at e; exact Nat.succ.inj e

theorem up_in (H : Nat) (a : Int) (ha : InB H a) : InB H (up H a) := by
  obtain ⟨c, hc, e⟩ := ha
  exact ⟨nxt H c, nxt_lt H c hc, up_coord H a c e⟩

theorem cancel_H (H : Nat) (a b : Int) (e : a + Int.ofNat H = b + Int.ofNat H) : a = b :=
  calc a = (a + Int.ofNat H) + (- Int.ofNat H) := by lib_int
    _ = (b + Int.ofNat H) + (- Int.ofNat H) := by rw [e]
    _ = b := by lib_int

theorem up_inj (H : Nat) (a b : Int) (ha : InB H a) (hb : InB H b) (e : up H a = up H b) : a = b := by
  obtain ⟨c, _, ec⟩ := ha
  obtain ⟨d, _, ed⟩ := hb
  have e1 : Int.ofNat (nxt H c) = Int.ofNat (nxt H d) := by
    rw [← up_coord H a c ec, ← up_coord H b d ed, e]
  have e2 : c = d := nxt_inj H c d (Int.ofNat.inj e1)
  apply cancel_H H
  rw [ec, ed, e2]

/-- a site of the box (coordinates in the form c − H) -/
def InBoxB (H : Nat) (z : Site) : Prop := InB H z.c0 ∧ InB H z.c1 ∧ InB H z.c2 ∧ InB H z.c3

theorem toNat_c (H : Nat) (a : Int) (c : Nat) (e : a + Int.ofNat H = Int.ofNat c) : Int.toNat (a + Int.ofNat H) = c := by
  rw [e]; rfl

/-- **the link index is injective on the box** -/
theorem linkIdx_injB (H : Nat) (z z' : Site) (μ ν : Dir) (hz : InBoxB H z) (hz' : InBoxB H z')
    (h : linkIdx H z μ = linkIdx H z' ν) : z = z' ∧ μ = ν := by
  obtain ⟨c0, h0, e0⟩ := hz.1
  obtain ⟨c1, h1, e1⟩ := hz.2.1
  obtain ⟨c2, h2, e2⟩ := hz.2.2.1
  obtain ⟨c3, h3, e3⟩ := hz.2.2.2
  obtain ⟨d0, g0, f0⟩ := hz'.1
  obtain ⟨d1, g1, f1⟩ := hz'.2.1
  obtain ⟨d2, g2, f2⟩ := hz'.2.2.1
  obtain ⟨d3, g3, f3⟩ := hz'.2.2.2
  have k : (((c0 * (2 * H) + c1) * (2 * H) + c2) * (2 * H) + c3) * 4 + μ.idx
      = (((d0 * (2 * H) + d1) * (2 * H) + d2) * (2 * H) + d3) * 4 + ν.idx := by
    have t := h
    unfold linkIdx at t
    change (((Int.toNat (z.c0 + Int.ofNat H) * (2 * H) + Int.toNat (z.c1 + Int.ofNat H)) * (2 * H)
        + Int.toNat (z.c2 + Int.ofNat H)) * (2 * H) + Int.toNat (z.c3 + Int.ofNat H)) * 4 + μ.idx
      = (((Int.toNat (z'.c0 + Int.ofNat H) * (2 * H) + Int.toNat (z'.c1 + Int.ofNat H)) * (2 * H)
        + Int.toNat (z'.c2 + Int.ofNat H)) * (2 * H) + Int.toNat (z'.c3 + Int.ofNat H)) * 4 + ν.idx at t
    rw [toNat_c H _ _ e0, toNat_c H _ _ e1, toNat_c H _ _ e2, toNat_c H _ _ e3, toNat_c H _ _ f0, toNat_c H _ _ f1,
      toNat_c H _ _ f2, toNat_c H _ _ f3] at t
    exact t
  have r4 := radix_inj 4 (idx_lt μ) (idx_lt ν) _ _ k
  have r3 := radix_inj (2 * H) h3 g3 _ _ r4.1
  have r2 := radix_inj (2 * H) h2 g2 _ _ r3.1
  have r1 := radix_inj (2 * H) h1 g1 _ _ r2.1
  have q0 : z.c0 = z'.c0 := cancel_H H _ _ (by rw [e0, f0, r1.1])
  have q1 : z.c1 = z'.c1 := cancel_H H _ _ (by rw [e1, f1, r1.2])
  have q2 : z.c2 = z'.c2 := cancel_H H _ _ (by rw [e2, f2, r2.2])
  have q3 : z.c3 = z'.c3 := cancel_H H _ _ (by rw [e3, f3, r3.2])
  exact ⟨site_ext z z' q0 q1 q2 q3, idx_inj μ ν r4.2⟩

theorem sh_in (H : Nat) (z : Site) (hz : InBoxB H z) : ∀ μ : Dir, InBoxB H (z.sh H μ)
  | .d0 => ⟨up_in H _ hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
  | .d1 => ⟨hz.1, up_in H _ hz.2.1, hz.2.2.1, hz.2.2.2⟩
  | .d2 => ⟨hz.1, hz.2.1, up_in H _ hz.2.2.1, hz.2.2.2⟩
  | .d3 => ⟨hz.1, hz.2.1, hz.2.2.1, up_in H _ hz.2.2.2⟩

theorem sh_inj (H : Nat) (z z' : Site) (hz : InBoxB H z) (hz' : InBoxB H z') :
    ∀ μ : Dir, z.sh H μ = z'.sh H μ → z = z'
  | .d0, h => by
    have e0 := congrArg Site.c0 h; have e1 := congrArg Site.c1 h
    have e2 := congrArg Site.c2 h; have e3 := congrArg Site.c3 h
    exact site_ext z z' (up_inj H _ _ hz.1 hz'.1 e0) e1 e2 e3
  | .d1, h => by
    have e0 := congrArg Site.c0 h; have e1 := congrArg Site.c1 h
    have e2 := congrArg Site.c2 h; have e3 := congrArg Site.c3 h
    exact site_ext z z' e0 (up_inj H _ _ hz.2.1 hz'.2.1 e1) e2 e3
  | .d2, h => by
    have e0 := congrArg Site.c0 h; have e1 := congrArg Site.c1 h
    have e2 := congrArg Site.c2 h; have e3 := congrArg Site.c3 h
    exact site_ext z z' e0 e1 (up_inj H _ _ hz.2.2.1 hz'.2.2.1 e2) e3
  | .d3, h => by
    have e0 := congrArg Site.c0 h; have e1 := congrArg Site.c1 h
    have e2 := congrArg Site.c2 h; have e3 := congrArg Site.c3 h
    exact site_ext z z' e0 e1 e2 (up_inj H _ _ hz.2.2.2 hz'.2.2.2 e3)

end TorusSh

#print axioms TorusSh.up_coord
#print axioms TorusSh.nxt_inj
#print axioms TorusSh.up_in
#print axioms TorusSh.up_inj
#print axioms TorusSh.linkIdx_injB
#print axioms TorusSh.sh_in
#print axioms TorusSh.sh_inj
