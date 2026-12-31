/-
  T330 piece 3420. found/Pnp3420 -- chain 3, step 18t-11h-20x(b5a): the caps of the gate step.
  The AND/OR gate step gateT R k, applied to a fold value within the caps CapV T G B K Sc Kw D, gives a value within
  the caps CapV T' G B' K (Sc + 1) 1 (D + 1), when T and the main time (R + 1)(D + 1) are at most T', the wire cap Kw
  is at most the slot wire cap K, and B and Sc are at most B' (gate_cap): one slot more, a single wire to it, depth
  one more. So the gate step has a code bound on every capped value, also in untaken branches of the dispatch.
    * mem_app_or, gate_cap.
  CIC dependence: none.
-/
import found.Pnp3404
namespace Found.Pnp3420
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3304 (encGK)
open Found.Pnp3332 (WR SR)
open Found.Pnp3336 (crTy encC gateT)
open Found.Pnp3383 (GKle)
open Found.Pnp3388 (allQ)
open Found.Pnp3402 (CapV CapW CapS)
open LibAccLayerC (GK)
open LibAccToLC (tMain)

variable {G : List Ty}

theorem mem_app_or {A : Type} (x : A) : forall (l m : List A), List.Mem x (l ++ m) -> List.Mem x l \/ List.Mem x m
  | [], _, h => Or.inr h
  | _ :: l, m, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' => exact (mem_app_or x l m h').elim (fun a => Or.inl (List.Mem.tail _ a)) Or.inr

/-- **the caps of the gate step.** -/
theorem gate_cap (T T' G1 B B' K Sc Kw D : Nat) (R : Tm G .nat) (k : Nat) (g : GK)
    (hg : encGK g = (k, ((0 : Nat), (0 : Nat)))) (hgk : GKle G1 g) (r : Env G) (v : Ty.D crTy)
    (h : CapV T G1 B K Sc Kw D v) (hT : T <= T') (hT2 : tMain (den R r) (D + 1) <= T') (hKw : Kw <= K)
    (hB : B <= B') (hSc : Sc <= B') :
    CapV T' G1 B' K (Sc + 1) 1 (D + 1) (den (gateT R k) (Env.cons v r)) := by
  have ⟨S, W, d, e, hS, hW, hd⟩ := h
  rw [e, Found.Pnp3336.den_gateT R k g hg r S W d]
  have hS1 := hS.1
  have hS2 := hS.2.1
  have hS3 := hS.2.2
  have ht : tMain (den R r) (d + 1) <= T' :=
    Nat.le_trans (Nat.mul_le_mul_left (Nat.succ (den R r)) (Nat.succ_le_succ hd)) hT2
  refine ⟨S ++ [(tMain (den R r) (d + 1), (g, W))], [((S.length, false), true)], d + 1, rfl,
    ⟨Found.Pnp3388.allQ_app T' G1 K S _ (Found.Pnp3388.allQ_mono T T' G1 K hT S hS1)
      ⟨⟨ht, hgk, Nat.le_trans hW.2 hKw⟩, True.intro⟩, fun s hs w hw => ?_, ?_⟩, ⟨fun w hw => ?_, Nat.le_refl 1⟩,
    Nat.succ_le_succ hd⟩
  · cases mem_app_or s S _ hs with
    | inl a => exact Nat.le_trans (hS2 s a w hw) hB
    | inr a =>
      cases a with
      | head => exact Nat.le_trans (hW.1 w hw) hB
      | tail _ a' => cases a'
  · rw [Found.Pnp2467.len_app]
    exact Nat.add_le_add_right hS3 1
  · cases hw with
    | head => exact Nat.le_trans hS3 hSc
    | tail _ a' => cases a'

end Found.Pnp3420

#print axioms Found.Pnp3420.mem_app_or
#print axioms Found.Pnp3420.gate_cap
