/-
  T330 piece 3248. found/Pnp3248 -- chain 3, step C3-7 s4 (TLA9f-18s-7): value bounds are monotone in the width.
  VB V tm r and V <= V' give VB V' tm r (vb_mono), by structural recursion on the term; under listrec the per-step
  bounds are carried by lrec_imp (Pnp3011). This lets bounds proved at different widths (the seed search, the seed
  table at width WT) be combined at one common width.
    * vb_mono.
  CIC dependence: none.
-/
import found.Pnp3011
namespace Found.Pnp3248
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3011 (lrec_imp)

/-- **value bounds are monotone in the width.** -/
theorem vb_mono (V V' : Nat) (hV : V <= V') : forall {G : List Ty} {t : Ty} (tm : Tm G t) (r : Env G),
    VB V tm r -> VB V' tm r
  | _, _, .var _, _, h => Nat.le_trans h hV
  | _, _, .zero, _, h => Nat.le_trans h hV
  | _, _, .succ n, r, h => ⟨Nat.le_trans h.1 hV, vb_mono V V' hV n r h.2⟩
  | _, _, .tt, _, h => Nat.le_trans h hV
  | _, _, .ff, _, h => Nat.le_trans h hV
  | _, _, .ite c x y, r, h =>
    ⟨Nat.le_trans h.1 hV, vb_mono V V' hV c r h.2.1, vb_mono V V' hV x r h.2.2.1, vb_mono V V' hV y r h.2.2.2⟩
  | _, _, .nil, _, h => Nat.le_trans h hV
  | _, _, .cons a l, r, h => ⟨Nat.le_trans h.1 hV, vb_mono V V' hV a r h.2.1, vb_mono V V' hV l r h.2.2⟩
  | _, _, .pair a l, r, h => ⟨Nat.le_trans h.1 hV, vb_mono V V' hV a r h.2.1, vb_mono V V' hV l r h.2.2⟩
  | _, _, .fst p, r, h => ⟨Nat.le_trans h.1 hV, vb_mono V V' hV p r h.2⟩
  | _, _, .snd p, r, h => ⟨Nat.le_trans h.1 hV, vb_mono V V' hV p r h.2⟩
  | _, _, .lett a tm, r, h => ⟨Nat.le_trans h.1 hV, vb_mono V V' hV a r h.2.1, vb_mono V V' hV tm _ h.2.2⟩
  | _, _, .natcase n z s, r, h =>
    ⟨Nat.le_trans h.1 hV, vb_mono V V' hV n r h.2.1, vb_mono V V' hV z r h.2.2.1,
      fun i hi => vb_mono V V' hV s _ (h.2.2.2 i hi)⟩
  | _, _, .listcase l z s, r, h =>
    ⟨Nat.le_trans h.1 hV, vb_mono V V' hV l r h.2.1, vb_mono V V' hV z r h.2.2.1,
      fun x tl hxt => vb_mono V V' hV s _ (h.2.2.2 x tl hxt)⟩
  | _, _, .natrec n z s, r, h =>
    ⟨Nat.le_trans h.1 hV, vb_mono V V' hV n r h.2.1, vb_mono V V' hV z r h.2.2.1,
      fun j hj => vb_mono V V' hV s _ (h.2.2.2 j hj)⟩
  | _, _, .listrec l z s, r, h =>
    ⟨Nat.le_trans h.1 hV, vb_mono V V' hV l r h.2.1, vb_mono V V' hV z r h.2.2.1,
      lrec_imp _ _ (fun _ _ hp => vb_mono V V' hV s _ hp) _ h.2.2.2⟩

end Found.Pnp3248

#print axioms Found.Pnp3248.vb_mono
