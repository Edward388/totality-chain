/-
  lang/PDTopCyc — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction), the top cycle of the base case
  (Δ, ∂Δ). Evaluation at a word τ is a linear functional on cochains, local to any complex containing τ (ev_lin,
  ev_loc), and composed with cob m it reads only the faces del τ i, i ≤ m (ev_cob_loc). So it is a relative cycle
  of (X, Y) in degree m whenever τ ∈ X and its m + 1 faces lie in Y (ev_cycle). For a closed complex X and its
  part short X N of words with fewer than N letters (sub_short), every word τ of X with m + 1 letters gives a
  relative cycle of (X, short X (m + 1)) (top_cycle); for X the closed simplex and τ its full word this is the
  fundamental class of (Δ, ∂Δ).
    ble_self, evW, short, sub_short, ev_lin, ev_loc, ev_cob_loc, ev_cycle, top_cycle
  Lean 4 core plus lang/PDCutTwo, lang/PDBall; proofs by hand, no axioms.
-/
import lang.PDCutTwo
import lang.PDBall
import lib.RingTac

namespace PDTopCyc

open DetChain LibRing SimpCob MVGlue PDLoc PDRel

theorem ble_self : ∀ a : Nat, Nat.ble a a = true
  | 0 => rfl
  | a + 1 => ble_self a

/-- the words of X with fewer than N letters. -/
def short (X : List Nat → Bool) (N : Nat) : List Nat → Bool := fun σ => X σ && Nat.blt σ.length N

theorem sub_short (X : List Nat → Bool) (N : Nat) (σ : List Nat) (h : short X N σ = true) : X σ = true :=
  PDBall.and_l' _ _ h

section
variable {R : Type} (K : CRing R)

/-- evaluation at a word. -/
def evW (τ : List Nat) : (List Nat → R) → R := fun ψ => ψ τ

theorem ev_lin (τ : List Nat) : Lin K (evW τ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem ev_loc (X : List Nat → Bool) (τ : List Nat) (hτ : X τ = true) : Loc X (evW (R := R) τ) :=
  fun _ _ h => h τ hτ

/-- **cob m followed by evaluation at τ reads only the faces of τ.** -/
theorem ev_cob_loc (Y : List Nat → Bool) (τ : List Nat) (m : Nat) (hf : ∀ i, i < m + 1 → Y (del τ i) = true) :
    Loc Y (fun θ => evW τ (cob K m θ)) := fun θ θ' h =>
  SimpCob.sum_ext_lt K _ _ (m + 1) (fun i hi => by
    show K.mul (sg K i) (θ (del τ i)) = K.mul (sg K i) (θ' (del τ i))
    rw [h _ (hf i hi)])

/-- **evaluation at a word of X with all faces in Y is a relative cycle of (X, Y).** -/
theorem ev_cycle (X Y : List Nat → Bool) (τ : List Nat) (m : Nat) (hτ : X τ = true)
    (hf : ∀ i, i < m + 1 → Y (del τ i) = true) : (rel K X Y m).Z (evW τ) :=
  ⟨⟨ev_lin K τ, ev_loc (R := R) X τ hτ⟩, ev_cob_loc K Y τ m hf⟩

/-- **a word of a closed complex with m + 1 letters is a relative cycle modulo the shorter words.** -/
theorem top_cycle (X : List Nat → Bool) (cX : Closed X) (τ : List Nat) (m : Nat) (hτ : X τ = true)
    (hl : τ.length = m + 1) : (rel K X (short X (m + 1)) m).Z (evW τ) :=
  ev_cycle K X _ τ m hτ (fun i hi => PDBall.and_t _ _ (cX τ i hτ) (by
    show Nat.ble ((del τ i).length + 1) (m + 1) = true
    rw [PDDeg.del_len τ i m hl hi]
    exact ble_self (m + 1)))

end

end PDTopCyc

#print axioms PDTopCyc.ble_self
#print axioms PDTopCyc.evW
#print axioms PDTopCyc.short
#print axioms PDTopCyc.sub_short
#print axioms PDTopCyc.ev_lin
#print axioms PDTopCyc.ev_loc
#print axioms PDTopCyc.ev_cob_loc
#print axioms PDTopCyc.ev_cycle
#print axioms PDTopCyc.top_cycle
