/-
  lang/SCBExtNat — SC_MAP step S11-B6 / S4g route G5, weight bookkeeping (2): the Lefschetz operators of the exterior
  algebra Λ^*(Q^(2g)) (lang/SCBExtSl2) on Nat-indexed vectors through the base-4 coding of lang/SCBExtEnc. A vector
  v : Nat → R is a family over (digit list s, tail t) by v(enc s t); put
      (L v)(i) = L_g(s ↦ v(enc s (tl i)))(dec i),   (Λ v)(i) = Λ_g(s ↦ v(enc s (tl i)))(dec i).
  Then L and Λ are linear in the sense of lang/SCBLag.Lin1 (lin_L, lin_Λ), and with the weight
  wt i = Σ digit weights of dec i (0, 1, 1, 2 for 1, x, y, x ∧ y):
      L(Λ v)(i) − Λ(L v)(i) = H(dec i) v(i)                                  (commN)
      H(s) = wt − g on valid digit lists                                     (Hg_wd)
      v homogeneous of weight e  ⇒  L(Λ v) − Λ(L v) = (e − g) v             (hcN: the sl2 hypothesis of
                                                                               lang/SCBSurjSl2.lefB_sl2 with N = g)
    dec_valid, aL_extV, aΛ_extV, Lg_extV, Λg_extV, LN, ΛN, ΛN_enc, LN_enc, commN, lin_L, lin_Λ, wdig, wd, wtN,
    Hg_wd, hcN
  Lean 4 core plus lang/SCBSurjSl2, lang/SCBExtWt, lang/SCBExtEnc; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBSurjSl2
import lang.SCBExtWt
import lang.SCBExtEnc

namespace SCBExtNat

open DetChain LibRing SCBLag SCBStringR SCBExtSl2 SCBExtWt SCBExtEnc
open SCBEig (ofN ofN_add)

theorem dec_valid : ∀ g i, Valid g (dec g i)
  | 0, _ => True.intro
  | g + 1, i => And.intro (q4_spec i).2 (dec_valid g (q4 i).1)

section
variable {R : Type} (K : CRing R)

theorem aL_extV (g : Nat) (f f' : List Nat → R) (h : ∀ u, Valid (g + 1) u → f u = f' u) :
    ∀ d t, Valid g t → aL K f d t = aL K f' d t
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, t, ht => h (0 :: t) (And.intro lt_0_4 ht)
  | _ + 4, _, _ => rfl

theorem aΛ_extV (g : Nat) (f f' : List Nat → R) (h : ∀ u, Valid (g + 1) u → f u = f' u) :
    ∀ d t, Valid g t → aΛ K f d t = aΛ K f' d t
  | 0, t, ht => h (3 :: t) (And.intro lt_3_4 ht)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | _ + 4, _, _ => rfl

theorem Lg_extV : ∀ g (f f' : List Nat → R), (∀ u, Valid g u → f u = f' u) → ∀ s, Valid g s → Lg K g f s = Lg K g f' s
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | g + 1, f, f', h, d :: t, hs => by
    have hs' : d < 4 ∧ Valid g t := hs
    show K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t) = K.add (aL K f' d t) (Lg K g (fun u => f' (d :: u)) t)
    rw [aL_extV K g f f' h d t hs'.2,
      Lg_extV g (fun u => f (d :: u)) (fun u => f' (d :: u)) (fun u hu => h (d :: u) (And.intro hs'.1 hu)) t hs'.2]

theorem Λg_extV : ∀ g (f f' : List Nat → R), (∀ u, Valid g u → f u = f' u) → ∀ s, Valid g s → Λg K g f s = Λg K g f' s
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | g + 1, f, f', h, d :: t, hs => by
    have hs' : d < 4 ∧ Valid g t := hs
    show K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t) = K.add (aΛ K f' d t) (Λg K g (fun u => f' (d :: u)) t)
    rw [aΛ_extV K g f f' h d t hs'.2,
      Λg_extV g (fun u => f (d :: u)) (fun u => f' (d :: u)) (fun u hu => h (d :: u) (And.intro hs'.1 hu)) t hs'.2]

/-- L on Nat-indexed vectors. -/
def LN (g : Nat) (v : Nat → R) (i : Nat) : R := Lg K g (fun s => v (enc s (tl g i))) (dec g i)

/-- Λ on Nat-indexed vectors. -/
def ΛN (g : Nat) (v : Nat → R) (i : Nat) : R := Λg K g (fun s => v (enc s (tl g i))) (dec g i)

theorem ΛN_enc (g : Nat) (v : Nat → R) (s : List Nat) (t : Nat) (hs : Valid g s) :
    ΛN K g v (enc s t) = Λg K g (fun s' => v (enc s' t)) s := by
  have h := dec_enc g s t hs
  show Λg K g (fun s' => v (enc s' (tl g (enc s t)))) (dec g (enc s t)) = Λg K g (fun s' => v (enc s' t)) s
  rw [h.1, h.2]

theorem LN_enc (g : Nat) (v : Nat → R) (s : List Nat) (t : Nat) (hs : Valid g s) :
    LN K g v (enc s t) = Lg K g (fun s' => v (enc s' t)) s := by
  have h := dec_enc g s t hs
  show Lg K g (fun s' => v (enc s' (tl g (enc s t)))) (dec g (enc s t)) = Lg K g (fun s' => v (enc s' t)) s
  rw [h.1, h.2]

/-- **[L, Λ] on Nat-indexed vectors is H(dec i).** -/
theorem commN (g : Nat) (v : Nat → R) (i : Nat) :
    K.add (LN K g (ΛN K g v) i) (K.neg (ΛN K g (LN K g v) i)) = K.mul (Hg K g (dec g i)) (v i) := by
  have e1 : LN K g (ΛN K g v) i = Lg K g (Λg K g (fun s' => v (enc s' (tl g i)))) (dec g i) :=
    Lg_extV K g (fun s => ΛN K g v (enc s (tl g i))) (Λg K g (fun s' => v (enc s' (tl g i))))
      (fun u hu => ΛN_enc K g v u (tl g i) hu) (dec g i) (dec_valid g i)
  have e2 : ΛN K g (LN K g v) i = Λg K g (Lg K g (fun s' => v (enc s' (tl g i)))) (dec g i) :=
    Λg_extV K g (fun s => LN K g v (enc s (tl g i))) (Lg K g (fun s' => v (enc s' (tl g i))))
      (fun u hu => LN_enc K g v u (tl g i) hu) (dec g i) (dec_valid g i)
  rw [e1, e2, ext_comm K g (fun s' => v (enc s' (tl g i))) (dec g i)]
  show K.mul (Hg K g (dec g i)) (v (enc (dec g i) (tl g i))) = K.mul (Hg K g (dec g i)) (v i)
  rw [enc_dec g i]

theorem lin_L (g : Nat) : Lin1 K (LN K g) :=
  ⟨fun v w k => Lg_add K g (fun s => v (enc s (tl g k))) (fun s => w (enc s (tl g k))) (dec g k),
   fun c v k => Lg_cmul K c g (fun s => v (enc s (tl g k))) (dec g k),
   fun v w h k => Lg_ext K g (fun s => v (enc s (tl g k))) (fun s => w (enc s (tl g k))) (fun s => h (enc s (tl g k))) (dec g k)⟩

theorem lin_Λ (g : Nat) : Lin1 K (ΛN K g) :=
  ⟨fun v w k => Λg_add K g (fun s => v (enc s (tl g k))) (fun s => w (enc s (tl g k))) (dec g k),
   fun c v k => Λg_cmul K c g (fun s => v (enc s (tl g k))) (dec g k),
   fun v w h k => Λg_ext K g (fun s => v (enc s (tl g k))) (fun s => w (enc s (tl g k))) (fun s => h (enc s (tl g k))) (dec g k)⟩

end

/-- the degree of a digit: 1 ↦ 0, x, y ↦ 1, x ∧ y ↦ 2. -/
def wdig : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ + 4 => 0

/-- the degree of a digit list (first g digits). -/
def wd : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | g + 1, d :: t => wdig d + wd g t

/-- the weight (cohomological degree) of the basis vector with index i. -/
def wtN (g i : Nat) : Nat := wd g (dec g i)

section
variable {R : Type} (K : CRing R)

/-- **H = degree − g on valid digit lists.** -/
theorem Hg_wd : ∀ g s, Valid g s → Hg K g s = K.add (ofN K (wd g s)) (K.neg (ofN K g))
  | 0, _, _ => by
    show K.zero = K.add K.zero (K.neg K.zero)
    lib_ring
  | _ + 1, [], h => False.elim h
  | g + 1, d :: t, h => by
    have h' : d < 4 ∧ Valid g t := h
    show K.add (hw K d) (Hg K g t) = K.add (ofN K (wdig d + wd g t)) (K.neg (K.add (ofN K g) K.one))
    rw [Hg_wd g t h'.2, ofN_add K (wdig d) (wd g t)]
    revert h'
    cases d with
    | zero =>
      intro _
      show K.add (K.neg K.one) (K.add (ofN K (wd g t)) (K.neg (ofN K g)))
        = K.add (K.add K.zero (ofN K (wd g t))) (K.neg (K.add (ofN K g) K.one))
      lib_ring
    | succ d1 =>
      cases d1 with
      | zero =>
        intro _
        show K.add K.zero (K.add (ofN K (wd g t)) (K.neg (ofN K g)))
          = K.add (K.add (K.add K.zero K.one) (ofN K (wd g t))) (K.neg (K.add (ofN K g) K.one))
        lib_ring
      | succ d2 =>
        cases d2 with
        | zero =>
          intro _
          show K.add K.zero (K.add (ofN K (wd g t)) (K.neg (ofN K g)))
            = K.add (K.add (K.add K.zero K.one) (ofN K (wd g t))) (K.neg (K.add (ofN K g) K.one))
          lib_ring
        | succ d3 =>
          cases d3 with
          | zero =>
            intro _
            show K.add K.one (K.add (ofN K (wd g t)) (K.neg (ofN K g)))
              = K.add (K.add (K.add (K.add K.zero K.one) K.one) (ofN K (wd g t))) (K.neg (K.add (ofN K g) K.one))
            lib_ring
          | succ d4 =>
            intro h4
            exact (lt4_absurd d4 h4.1).elim

/-- **the sl2 hypothesis of SCBSurjSl2.lefB_sl2 for the exterior algebra: [L, Λ] v = (e − g) v on weight e.** -/
theorem hcN (g e : Nat) (v : Nat → R) (hv : HomR K (wtN g) e v) (i : Nat) :
    K.add (LN K g (ΛN K g v) i) (K.neg (ΛN K g (LN K g v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K g))) (v i) := by
  rw [commN K g v i, Hg_wd K g (dec g i) (dec_valid g i)]
  cases Nat.decEq (wtN g i) e with
  | isTrue h =>
    have h' : wd g (dec g i) = e := h
    rw [h']
  | isFalse h =>
    rw [hv i h]
    lib_ring

end

end SCBExtNat

#print axioms SCBExtNat.dec_valid
#print axioms SCBExtNat.aL_extV
#print axioms SCBExtNat.aΛ_extV
#print axioms SCBExtNat.Lg_extV
#print axioms SCBExtNat.Λg_extV
#print axioms SCBExtNat.LN
#print axioms SCBExtNat.ΛN
#print axioms SCBExtNat.ΛN_enc
#print axioms SCBExtNat.LN_enc
#print axioms SCBExtNat.commN
#print axioms SCBExtNat.lin_L
#print axioms SCBExtNat.lin_Λ
#print axioms SCBExtNat.wdig
#print axioms SCBExtNat.wd
#print axioms SCBExtNat.wtN
#print axioms SCBExtNat.Hg_wd
#print axioms SCBExtNat.hcN
