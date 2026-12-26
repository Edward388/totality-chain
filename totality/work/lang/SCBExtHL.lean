/-
  lang/SCBExtHL — SC_MAP step S4g route G5 (hard Lefschetz for the exterior algebra Λ^*(Q^(2g)), the cohomology of an
  abelian variety of dimension g, with the Kahler class ω = Σ x_i ∧ y_i). Weight bookkeeping (3) for the Nat-indexed
  operators of lang/SCBExtNat: L raises the weight by 2 and Λ lowers it by 2 (Lg_zero_w, Λg_zero_w, hLw, hΛw),
  weights are at most 2g (wd_le, hbd), Λ kills weights 0 and 1 (hΛ0, hΛ1). With the sl2 relation hcN, lang/SCBInjSl2
  and lang/SCBSurjSl2 give, over any commutative ring in which 1, 2, 3, … are invertible, for m + k = g:
      L^k : H^m → H^(m+2k) is injective                                     (hl_inj)
      L^k : H^m → H^(m+2k) is surjective                                    (hl_surj)
  i.e. the hard Lefschetz theorem for abelian varieties (on Λ^*(Q^(2g)) ⊗ a spectator tail), proved from the sl2
  triple, route G5 of the S4g attack plan.
    wdig_le, wd_le, hbd, Lg_zero_w, Λg_zero_w, wt_enc, hLw, hΛw, hΛ0, hΛ1, hl_inj, hl_surj
  Lean 4 core plus lang/SCBExtNat; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBExtNat

namespace SCBExtHL

open DetChain LibRing SCBLag SCBStringR SCBExtSl2 SCBExtWt SCBExtEnc SCBExtNat
open SCBEig (ofN ofN_add)

theorem wdig_le : ∀ d, wdig d ≤ 2
  | 0 => Nat.zero_le 2
  | 1 => Nat.le.step Nat.le.refl
  | 2 => Nat.le.step Nat.le.refl
  | 3 => Nat.le.refl
  | _ + 4 => Nat.zero_le 2

theorem wd_le : ∀ g s, wd g s ≤ g + g
  | 0, _ => Nat.le.refl
  | _ + 1, [] => Nat.zero_le _
  | g + 1, d :: t => by
    have e : g + 1 + (g + 1) = 2 + (g + g) := by lib_nat
    show wdig d + wd g t ≤ g + 1 + (g + 1)
    rw [e]
    exact Nat.add_le_add (wdig_le d) (wd_le g t)

theorem hbd (g : Nat) : ∀ i, wtN g i ≤ g + g := fun i => wd_le g (dec g i)

section
variable {R : Type} (K : CRing R)

/-- **L raises the weight by 2** (with an offset c for the stripped digits). -/
theorem Lg_zero_w (e : Nat) : ∀ g (f : List Nat → R) s c, Valid g s →
    (∀ u, Valid g u → (c + wd g u = e → False) → f u = K.zero) → (c + wd g s = e + 2 → False) → Lg K g f s = K.zero
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _ => rfl
  | g + 1, f, d :: t, c, hs, hf, hw => by
    have hs' : d < 4 ∧ Valid g t := hs
    have h1 : aL K f d t = K.zero := by
      revert hs' hw
      cases d with
      | zero => intro _ _; rfl
      | succ d1 =>
        cases d1 with
        | zero => intro _ _; rfl
        | succ d2 =>
          cases d2 with
          | zero => intro _ _; rfl
          | succ d3 =>
            cases d3 with
            | zero =>
              intro hw hs'
              show f (0 :: t) = K.zero
              refine hf (0 :: t) (And.intro lt_0_4 hs'.2) (fun h => hw ?_)
              have h' : c + (0 + wd g t) = e := h
              have e1 : c + (2 + wd g t) = c + (0 + wd g t) + 2 := by lib_nat
              show c + (2 + wd g t) = e + 2
              rw [e1, h']
            | succ d4 => intro _ _; rfl
    have h2 : Lg K g (fun u => f (d :: u)) t = K.zero :=
      Lg_zero_w e g (fun u => f (d :: u)) t (c + wdig d) hs'.2
        (fun u hu hcu => hf (d :: u) (And.intro hs'.1 hu) (fun h => hcu (by
          have e1 : c + wdig d + wd g u = c + (wdig d + wd g u) := by lib_nat
          rw [e1]
          exact h)))
        (fun h => hw (by
          have e1 : c + (wdig d + wd g t) = c + wdig d + wd g t := by lib_nat
          show c + (wdig d + wd g t) = e + 2
          rw [e1]
          exact h))
    show K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t) = K.zero
    rw [h1, h2]
    lib_ring

/-- **Λ lowers the weight by 2.** -/
theorem Λg_zero_w (E : Nat) : ∀ g (f : List Nat → R) s c, Valid g s →
    (∀ u, Valid g u → (c + wd g u = E → False) → f u = K.zero) → (c + wd g s + 2 = E → False) → Λg K g f s = K.zero
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _ => rfl
  | g + 1, f, d :: t, c, hs, hf, hw => by
    have hs' : d < 4 ∧ Valid g t := hs
    have h1 : aΛ K f d t = K.zero := by
      revert hs' hw
      cases d with
      | zero =>
        intro hw hs'
        show f (3 :: t) = K.zero
        refine hf (3 :: t) (And.intro lt_3_4 hs'.2) (fun h => hw ?_)
        have h' : c + (2 + wd g t) = E := h
        have e1 : c + (0 + wd g t) + 2 = c + (2 + wd g t) := by lib_nat
        show c + (0 + wd g t) + 2 = E
        rw [e1, h']
      | succ d1 =>
        intro _ _
        cases d1 with
        | zero => rfl
        | succ d2 =>
          cases d2 with
          | zero => rfl
          | succ d3 =>
            cases d3 with
            | zero => rfl
            | succ _ => rfl
    have h2 : Λg K g (fun u => f (d :: u)) t = K.zero :=
      Λg_zero_w E g (fun u => f (d :: u)) t (c + wdig d) hs'.2
        (fun u hu hcu => hf (d :: u) (And.intro hs'.1 hu) (fun h => hcu (by
          have e1 : c + wdig d + wd g u = c + (wdig d + wd g u) := by lib_nat
          rw [e1]
          exact h)))
        (fun h => hw (by
          have e1 : c + (wdig d + wd g t) + 2 = c + wdig d + wd g t + 2 := by lib_nat
          show c + (wdig d + wd g t) + 2 = E
          rw [e1]
          exact h))
    show K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t) = K.zero
    rw [h1, h2]
    lib_ring

theorem wt_enc (g : Nat) (u : List Nat) (t : Nat) (hu : Valid g u) : wtN g (enc u t) = wd g u := by
  show wd g (dec g (enc u t)) = wd g u
  rw [(dec_enc g u t hu).1]

theorem hLw (g : Nat) : ∀ e (v : Nat → R), HomR K (wtN g) e v → HomR K (wtN g) (e + 2) (LN K g v) :=
  fun e v hv i hi =>
    Lg_zero_w K e g (fun s => v (enc s (tl g i))) (dec g i) 0 (dec_valid g i)
      (fun u hu hcu => hv (enc u (tl g i)) (fun h => hcu (by
        have e1 : 0 + wd g u = wd g u := by lib_nat
        rw [e1, ← wt_enc g u (tl g i) hu]
        exact h)))
      (fun h => hi (by
        have e1 : 0 + wd g (dec g i) = wd g (dec g i) := by lib_nat
        rw [e1] at h
        exact h))

theorem hΛw (g : Nat) : ∀ e (v : Nat → R), HomR K (wtN g) (e + 2) v → HomR K (wtN g) e (ΛN K g v) :=
  fun e v hv i hi =>
    Λg_zero_w K (e + 2) g (fun s => v (enc s (tl g i))) (dec g i) 0 (dec_valid g i)
      (fun u hu hcu => hv (enc u (tl g i)) (fun h => hcu (by
        have e1 : 0 + wd g u = wd g u := by lib_nat
        rw [e1, ← wt_enc g u (tl g i) hu]
        exact h)))
      (fun h => hi (by
        have e1 : 0 + wd g (dec g i) + 2 = wd g (dec g i) + 2 := by lib_nat
        rw [e1] at h
        exact Nat.succ.inj (Nat.succ.inj h)))

theorem hΛ0 (g : Nat) (v : Nat → R) (hv : HomR K (wtN g) 0 v) (i : Nat) : ΛN K g v i = K.zero :=
  Λg_zero_w K 0 g (fun s => v (enc s (tl g i))) (dec g i) 0 (dec_valid g i)
    (fun u hu hcu => hv (enc u (tl g i)) (fun h => hcu (by
      have e1 : 0 + wd g u = wd g u := by lib_nat
      rw [e1, ← wt_enc g u (tl g i) hu]
      exact h)))
    (fun h => Nat.noConfusion h)

theorem hΛ1 (g : Nat) (v : Nat → R) (hv : HomR K (wtN g) 1 v) (i : Nat) : ΛN K g v i = K.zero :=
  Λg_zero_w K 1 g (fun s => v (enc s (tl g i))) (dec g i) 0 (dec_valid g i)
    (fun u hu hcu => hv (enc u (tl g i)) (fun h => hcu (by
      have e1 : 0 + wd g u = wd g u := by lib_nat
      rw [e1, ← wt_enc g u (tl g i) hu]
      exact h)))
    (fun h => Nat.noConfusion (Nat.succ.inj h))

/-- **hard Lefschetz for Λ^*(Q^(2g)), injectivity: L^k v = 0 on weight m (m + k = g) forces v = 0.** -/
theorem hl_inj (g : Nat) (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    ∀ m k, m + k = g → ∀ v : Nat → R, HomR K (wtN g) m v → (∀ i, itR (LN K g) k v i = K.zero) → ∀ i, v i = K.zero :=
  SCBInjSl2.inj_sl2 K (wtN g) g (LN K g) (ΛN K g) (lin_L K g) (lin_Λ K g) (hLw K g) (hΛw K g)
    (fun e v hv i => hcN K g e v hv i) (hΛ0 K g) (hΛ1 K g) inv hinv

/-- **hard Lefschetz for Λ^*(Q^(2g)), surjectivity: every y of weight m + 2k is L^k of a weight-m vector.** -/
theorem hl_surj (g : Nat) (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    ∀ m k, m + k = g → ∀ y : Nat → R, HomR K (wtN g) (m + k + k) y →
      Exists fun u : Nat → R => HomR K (wtN g) m u ∧ ∀ i, itR (LN K g) k u i = y i :=
  SCBSurjSl2.surj_sl2 K (wtN g) g (LN K g) (ΛN K g) (lin_L K g) (lin_Λ K g) (hLw K g) (hΛw K g)
    (fun e v hv i => hcN K g e v hv i) (hbd g) inv hinv

end

end SCBExtHL

#print axioms SCBExtHL.wdig_le
#print axioms SCBExtHL.wd_le
#print axioms SCBExtHL.hbd
#print axioms SCBExtHL.Lg_zero_w
#print axioms SCBExtHL.Λg_zero_w
#print axioms SCBExtHL.wt_enc
#print axioms SCBExtHL.hLw
#print axioms SCBExtHL.hΛw
#print axioms SCBExtHL.hΛ0
#print axioms SCBExtHL.hΛ1
#print axioms SCBExtHL.hl_inj
#print axioms SCBExtHL.hl_surj
