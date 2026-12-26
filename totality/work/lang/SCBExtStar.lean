/-
  lang/SCBExtStar — SC_MAP step S11-B6 (Lieberman's route to B for abelian varieties): on the exterior algebra
  Λ^*(Q^(2g)) of lang/SCBExtSl2, the dual Lefschetz operator is a conjugate of L,
      Λ = σ L σ,   σ : digit 0 ↔ 3 (1 ↔ x ∧ y), 1 ↔ 2 (x ↔ y), an involution                    (star_conj)
  on digit lists, and on Nat-indexed vectors through the coding of lang/SCBExtEnc (starN_conj). So once σ (a
  Fourier/Hodge-star type correspondence) is algebraic, Λ is algebraic and B holds: B6 reduces to the algebraicity
  of σ alone.
    sd, sig, sd_sd, sig_sig, sd_lt, sig_valid, star_conj, starN, starN_enc, starN_conj
  Lean 4 core plus lang/SCBExtNat; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtNat

namespace SCBExtStar

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat

/-- the digit involution 0 ↔ 3, 1 ↔ 2. -/
def sd : Nat → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | n + 4 => n + 4

/-- σ on digit lists. -/
def sig : List Nat → List Nat
  | [] => []
  | d :: t => sd d :: sig t

theorem sd_sd : ∀ d, sd (sd d) = d
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem sig_sig : ∀ s, sig (sig s) = s
  | [] => rfl
  | d :: t => by
    show sd (sd d) :: sig (sig t) = d :: t
    rw [sd_sd d, sig_sig t]

theorem sd_lt : ∀ d, d < 4 → sd d < 4
  | 0, _ => lt_3_4
  | 1, _ => lt_2_4
  | 2, _ => lt_1_4
  | 3, _ => lt_0_4
  | n + 4, h => (lt4_absurd n h).elim

theorem sig_valid : ∀ g s, Valid g s → Valid g (sig s)
  | 0, [], _ => True.intro
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: t, h => by
    have h' : d < 4 ∧ Valid g t := h
    exact And.intro (sd_lt d h'.1) (sig_valid g t h'.2)

section
variable {R : Type} (K : CRing R)

/-- **Λ = σ L σ on digit lists.** -/
theorem star_conj : ∀ g (f : List Nat → R) s, Lg K g (fun u => f (sig u)) (sig s) = Λg K g f s
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | g + 1, f, d :: t => by
    have e1 : Lg K g (fun u => f (sig (sd d :: u))) (sig t) = Lg K g (fun u => f (d :: sig u)) (sig t) :=
      Lg_ext K g (fun u => f (sig (sd d :: u))) (fun u => f (d :: sig u)) (fun u => by
        show f (sd (sd d) :: sig u) = f (d :: sig u)
        rw [sd_sd d]) (sig t)
    have ih := star_conj g (fun u => f (d :: u)) t
    have h0 : aL K (fun u => f (sig u)) (sd d) (sig t) = aΛ K f d t := by
      cases d with
      | zero =>
        show f (sig (0 :: sig t)) = f (3 :: t)
        show f (3 :: sig (sig t)) = f (3 :: t)
        rw [sig_sig t]
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ d2 =>
          cases d2 with
          | zero => rfl
          | succ d3 =>
            cases d3 with
            | zero => rfl
            | succ _ => rfl
    show K.add (aL K (fun u => f (sig u)) (sd d) (sig t)) (Lg K g (fun u => f (sig (sd d :: u))) (sig t))
      = K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t)
    rw [h0, e1, ih]

/-- σ on Nat-indexed vectors. -/
def starN (g : Nat) (v : Nat → R) (i : Nat) : R := v (enc (sig (dec g i)) (tl g i))

theorem starN_enc (g : Nat) (v : Nat → R) (s : List Nat) (t : Nat) (hs : Valid g s) :
    starN g v (enc s t) = v (enc (sig s) t) := by
  have h := dec_enc g s t hs
  show v (enc (sig (dec g (enc s t))) (tl g (enc s t))) = v (enc (sig s) t)
  rw [h.1, h.2]

/-- **Λ = σ L σ on Nat-indexed vectors.** -/
theorem starN_conj (g : Nat) (v : Nat → R) (i : Nat) : starN g (LN K g (starN g v)) i = ΛN K g v i := by
  have hv := sig_valid g (dec g i) (dec_valid g i)
  have e1 : starN g (LN K g (starN g v)) i = Lg K g (fun s => starN g v (enc s (tl g i))) (sig (dec g i)) :=
    LN_enc K g (starN g v) (sig (dec g i)) (tl g i) hv
  have e2 : Lg K g (fun s => starN g v (enc s (tl g i))) (sig (dec g i))
      = Lg K g (fun u => (fun s => v (enc s (tl g i))) (sig u)) (sig (dec g i)) :=
    Lg_extV K g _ _ (fun u hu => starN_enc g v u (tl g i) hu) (sig (dec g i)) hv
  rw [e1, e2]
  exact star_conj K g (fun s => v (enc s (tl g i))) (dec g i)

end

end SCBExtStar

#print axioms SCBExtStar.sd
#print axioms SCBExtStar.sig
#print axioms SCBExtStar.sd_sd
#print axioms SCBExtStar.sig_sig
#print axioms SCBExtStar.sd_lt
#print axioms SCBExtStar.sig_valid
#print axioms SCBExtStar.star_conj
#print axioms SCBExtStar.starN
#print axioms SCBExtStar.starN_enc
#print axioms SCBExtStar.starN_conj
