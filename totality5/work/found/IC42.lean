/-
  T153 ((infinity,1)-categories), part 42. found/IC42 — inner horns of
  S = N^hc(Kan), II: face descriptions.  For vertices a <= b of the horn and
  a face t (t /= k) not containing a or b, the face yields a value of the map
  phi_ab at a cube c and a point x:
    Dval = phi^(t)_(a1 b1)(c ∘ sk t, x),   sk t a1 = a, sk t b1 = b,
  which is a legitimate value when c_t = 0 in case a < t < b.  Desc collects
  these descriptions; they are invariant under equality and under the
  simplicial operators, and every pair (a, b) other than (0, n+2) has one
  (from face 0 or from the last face).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC41

namespace Found

namespace IC

open Simp

universe w

theorem sk_lt_sk (t : Nat) {x y : Nat} (h : x < y) : sk t x < sk t y :=
  match Nat.lt_or_ge x t, Nat.lt_or_ge y t with
  | .inl hx, .inl hy => by rw [sk_lt hx, sk_lt hy]; exact h
  | .inl hx, .inr hy => by rw [sk_lt hx, sk_ge hy]; exact Nat.lt_succ_of_lt h
  | .inr hx, .inl hy => absurd (Nat.lt_of_lt_of_le (Nat.lt_trans h hy) hx) (Nat.lt_irrefl x)
  | .inr hx, .inr hy => by rw [sk_ge hx, sk_ge hy]; exact Nat.succ_lt_succ h

theorem sk_le_sk (t : Nat) {x y : Nat} (h : x ≤ y) : sk t x ≤ sk t y :=
  match Nat.lt_or_ge x y with
  | .inl hl => Nat.le_of_lt (sk_lt_sk t hl)
  | .inr hg => Nat.le_of_eq (congrArg (sk t) (Nat.le_antisymm h hg))

theorem lt_of_sk_lt (t : Nat) {x y : Nat} (h : sk t x < sk t y) : x < y :=
  match Nat.lt_or_ge x y with
  | .inl hl => hl
  | .inr hg => absurd (Nat.lt_of_lt_of_le h (sk_le_sk t hg)) (Nat.lt_irrefl _)

theorem le_of_sk_le (t : Nat) {x y : Nat} (h : sk t x ≤ sk t y) : x ≤ y :=
  match Nat.lt_or_ge y x with
  | .inl hl => absurd (Nat.lt_of_le_of_lt h (sk_lt_sk t hl)) (Nat.lt_irrefl _)
  | .inr hg => hg

section desc

variable {n k : Nat} (h : Horn (SpS.{w}) n k) (hk0 : 0 < k) (hk : k < n + 2)

/-- the value of phi_ab given by face t -/
def Dval (t : Nat) (ht : t ≤ n + 2) (htk : t ≠ k) {a b a1 b1 : Nat} (h1 : a1 ≤ b1) (h2 : b1 ≤ n + 1)
    (ea : sk t a1 = a) (eb : sk t b1 = b) {q : Nat} (c : Nat → DHom q 1) (x : ((Xv h a).obj (q : Nat)).car) :
    ((Xv h b).obj (q : Nat)).car :=
  castS (congrArg (Xv h) eb) (((yF h hk0 hk t ht htk).φ a1 b1 h1 h2).app q
    (⟨fun u => c (sk t u)⟩, castS (congrArg (Xv h) ea.symm) x))

/-- y is a face value of phi_ab at (c, x) -/
def Desc (a b q : Nat) (c : Nat → DHom q 1) (x : ((Xv h a).obj (q : Nat)).car) (y : ((Xv h b).obj (q : Nat)).car) :
    Prop :=
  ∃ (t a1 b1 : Nat) (ht : t ≤ n + 2) (htk : t ≠ k) (h1 : a1 ≤ b1) (h2 : b1 ≤ n + 1) (ea : sk t a1 = a)
    (eb : sk t b1 = b), (a < t → t < b → ∀ r, r ≤ q → (c t).f r = 0) ∧
    ((Xv h b).obj (q : Nat)).eqv y (Dval h hk0 hk t ht htk h1 h2 ea eb c x)

/-- the face cube of a cube equal on (a, b) is equal on (a1, b1) -/
theorem ceq_face {t a b a1 b1 q : Nat} (ea : sk t a1 = a) (eb : sk t b1 = b) {c c' : Nat → DHom q 1}
    (hc : CEq a b c c') : CEq a1 b1 (fun u => c (sk t u)) (fun u => c' (sk t u)) :=
  fun u h1 h2 r hr => hc (sk t u) (Nat.lt_of_le_of_lt (Nat.le_of_eq ea.symm) (sk_lt_sk t h1))
    (Nat.lt_of_lt_of_le (sk_lt_sk t h2) (Nat.le_of_eq eb)) r hr

theorem dval_eqv (t : Nat) (ht : t ≤ n + 2) (htk : t ≠ k) {a b a1 b1 : Nat} (h1 : a1 ≤ b1) (h2 : b1 ≤ n + 1)
    (ea : sk t a1 = a) (eb : sk t b1 = b) {q : Nat} {c c' : Nat → DHom q 1} (hc : CEq a b c c')
    {x x' : ((Xv h a).obj (q : Nat)).car} (hx : ((Xv h a).obj (q : Nat)).eqv x x') :
    ((Xv h b).obj (q : Nat)).eqv (Dval h hk0 hk t ht htk h1 h2 ea eb c x) (Dval h hk0 hk t ht htk h1 h2 ea eb c' x') :=
  castS_eqv _ (((yF h hk0 hk t ht htk).φ a1 b1 h1 h2).app_eqv q
    ⟨ceq_face ea eb hc, castS_eqv _ hx⟩)

theorem desc_eqv {a b q : Nat} {c c' : Nat → DHom q 1} {x x' : ((Xv h a).obj (q : Nat)).car}
    {y y' : ((Xv h b).obj (q : Nat)).car} (hc : CEq a b c c') (hx : ((Xv h a).obj (q : Nat)).eqv x x')
    (hy : ((Xv h b).obj (q : Nat)).eqv y y') (hd : Desc h hk0 hk a b q c x y) : Desc h hk0 hk a b q c' x' y' :=
  match hd with
  | ⟨t, a1, b1, ht, htk, h1, h2, ea, eb, hz, hv⟩ => ⟨t, a1, b1, ht, htk, h1, h2, ea, eb,
      fun hat htb r hr => (hc t hat htb r hr).symm.trans (hz hat htb r hr),
      ((Xv h b).obj (q : Nat)).trans (((Xv h b).obj (q : Nat)).symm hy)
        (((Xv h b).obj (q : Nat)).trans hv (dval_eqv h hk0 hk t ht htk h1 h2 ea eb hc hx))⟩

theorem dval_mp (t : Nat) (ht : t ≤ n + 2) (htk : t ≠ k) {a b a1 b1 : Nat} (h1 : a1 ≤ b1) (h2 : b1 ≤ n + 1)
    (ea : sk t a1 = a) (eb : sk t b1 = b) {q' q : Nat} (g : DHom q' q) (c : Nat → DHom q 1)
    (x : ((Xv h a).obj (q : Nat)).car) :
    ((Xv h b).obj (q' : Nat)).eqv (Dval h hk0 hk t ht htk h1 h2 ea eb (fun u => dComp g (c u)) (mp (Xv h a) g x))
      (mp (Xv h b) g (Dval h hk0 hk t ht htk h1 h2 ea eb c x)) :=
  have e1 : castS (congrArg (Xv h) ea.symm) (mp (Xv h a) g x) = mp (Xv h (sk t a1)) g (castS (congrArg (Xv h) ea.symm) x) :=
    castS_mp _ g x
  have e2 : castS (congrArg (Xv h) eb) (mp (Xv h (sk t b1)) g
      (((yF h hk0 hk t ht htk).φ a1 b1 h1 h2).app q (⟨fun u => c (sk t u)⟩, castS (congrArg (Xv h) ea.symm) x))) =
      mp (Xv h b) g (Dval h hk0 hk t ht htk h1 h2 ea eb c x) := castS_mp _ g _
  have m1 : ((Xv h (sk t b1)).obj (q' : Nat)).eqv
      (((yF h hk0 hk t ht htk).φ a1 b1 h1 h2).app q' (⟨fun u => dComp g (c (sk t u))⟩,
        castS (congrArg (Xv h) ea.symm) (mp (Xv h a) g x)))
      (mp (Xv h (sk t b1)) g (((yF h hk0 hk t ht htk).φ a1 b1 h1 h2).app q
        (⟨fun u => c (sk t u)⟩, castS (congrArg (Xv h) ea.symm) x))) := by
    rw [e1]
    exact ((yF h hk0 hk t ht htk).φ a1 b1 h1 h2).nat g (⟨fun u => c (sk t u)⟩, castS (congrArg (Xv h) ea.symm) x)
  by
    show ((Xv h b).obj (q' : Nat)).eqv (castS (congrArg (Xv h) eb) (((yF h hk0 hk t ht htk).φ a1 b1 h1 h2).app q'
        (⟨fun u => dComp g (c (sk t u))⟩, castS (congrArg (Xv h) ea.symm) (mp (Xv h a) g x)))) _
    rw [← e2]
    exact castS_eqv _ m1

theorem desc_mp {a b q' q : Nat} (g : DHom q' q) {c : Nat → DHom q 1} {x : ((Xv h a).obj (q : Nat)).car}
    {y : ((Xv h b).obj (q : Nat)).car} (hd : Desc h hk0 hk a b q c x y) :
    Desc h hk0 hk a b q' (fun u => dComp g (c u)) (mp (Xv h a) g x) (mp (Xv h b) g y) :=
  match hd with
  | ⟨t, a1, b1, ht, htk, h1, h2, ea, eb, hz, hv⟩ => ⟨t, a1, b1, ht, htk, h1, h2, ea, eb,
      fun hat htb r hr => hz hat htb (g.f r) (g.bound r hr),
      ((Xv h b).obj (q' : Nat)).trans (mp_eqv (Xv h b) g hv)
        (((Xv h b).obj (q' : Nat)).symm (dval_mp h hk0 hk t ht htk h1 h2 ea eb g c x))⟩

/-- every pair other than (0, n + 2) has a face value -/
theorem desc_ex {a b : Nat} (hab : a ≤ b) (hb : b ≤ n + 2) (hne : 0 < a ∨ b < n + 2) {q : Nat}
    (c : Nat → DHom q 1) (x : ((Xv h a).obj (q : Nat)).car) : ∃ y, Desc h hk0 hk a b q c x y :=
  match a, b, hab, hb, hne, x with
  | a' + 1, b' + 1, hab, hb, _, _ => ⟨_, 0, a', b', Nat.zero_le _, ne_of_lt' hk0, Nat.le_of_succ_le_succ hab,
      Nat.le_of_succ_le_succ hb, rfl, rfl, fun h0 _ => absurd h0 (Nat.not_lt_zero _),
      ((Xv h (b' + 1)).obj (q : Nat)).refl _⟩
  | a' + 1, 0, hab, _, _, _ => absurd hab (Nat.not_succ_le_zero a')
  | 0, b, _, _, hne, _ =>
    have hb' : b < n + 2 := hne.elim (fun h0 => absurd h0 (Nat.lt_irrefl 0)) id
    ⟨_, n + 2, 0, b, Nat.le_refl _, fun e => ne_of_lt' hk e.symm, Nat.zero_le b, Nat.le_of_lt_succ hb',
      rfl, sk_lt hb', fun _ h2 => absurd (Nat.lt_trans h2 hb') (Nat.lt_irrefl _),
      ((Xv h b).obj (q : Nat)).refl _⟩

end desc

end IC

end Found

#print axioms Found.IC.sk_lt_sk
#print axioms Found.IC.lt_of_sk_lt
#print axioms Found.IC.le_of_sk_le
#print axioms Found.IC.Dval
#print axioms Found.IC.ceq_face
#print axioms Found.IC.desc_eqv
#print axioms Found.IC.dval_mp
#print axioms Found.IC.desc_mp
#print axioms Found.IC.desc_ex
#print axioms Found.IC.sk_le_sk
#print axioms Found.IC.dval_eqv
