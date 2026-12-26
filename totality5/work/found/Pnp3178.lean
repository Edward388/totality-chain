/-
  T330 piece 3178. found/Pnp3178 -- H67 route (i), MagU piece MU3c-28b-6r5: the bottom elements of the two list maps lie
  in the wider loop domain. A loop query element whose round points are empty or of the padded length lies in D00
  (d00_of, the QIn0 form of Pnp3168.d0_of). With the context predicates Cc2P (answer-map contexts enc c0 y' with the
  loop data and an empty or padded candidate y') and CcP (candidate-map contexts enc (cList xs) c0 whose seeds are
  tr m with m < |gs| and coded seed tables), the bottom element of the answer map (seed tr 0) lies in D00 (hd02_of)
  and the bottom element of the candidate map (candidate []) lies in DG0 when the answer bound pe Bh2 is at least 18
  (hd0_of; kb_le: a coded answer bit has length at most 18). These are the conditions hd02 and hd0 of cf_loopG0.
    * d00_of, Dat, Cc2P, CcP, kb_le, hd02_of, hd0_of.
  CIC dependence: none.
-/
import found.Pnp3176
import found.Pnp3168
namespace Found.Pnp3178
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp1001 (RM)
open Found.Pnp3028 (CT)
open Found.Pnp3056 (KB)
open Found.Pnp3060 (inner inner_val)
open Found.Pnp3108 (revL)
open Found.Pnp3139 (stQ)
open Found.Pnp3160 (ctxG selS gR_val)
open Found.Pnp3173 (LenT0)
open Found.Pnp3174 (QIn0 len0_app)
open Found.Pnp3175 (RG0)
open Found.Pnp3176 (D00 QF0 DG0)

/-- **a loop query element with empty or padded round points lies in D00.** -/
theorem d00_of (yst : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (hy : yst.2 = revL ps)
    (T y' : List Bool) (m n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool) (ws : List (List Bool))
    (hm : m < gs.length) (hs : selS gs m = cList (fun x => x) ws) (hL : LenT0 T.length (ps ++ [y'])) :
    D00 (enc (enc (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y')
      (enc (tr m) [])) := by
  show RG0 (Found.Pnp3156.reG (Found.Pnp3111.dropC _))
  rw [Found.Pnp3111.dropC_val (P := .list .bool) yst, hy]
  exact Eq.mpr (congrArg RG0
    (Found.Pnp3156.reG_val T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) y' ps m))
    ⟨⟨m, n, L, l, ctxG hh gs rest, y', T, ps, rfl, hL⟩, ws, (gR_val m n L l hh gs rest y' T ps hm).trans hs⟩

/-- the loop data of a context: the coded current point list, the table, the parameters and the seed table. -/
def Dat (c0 : List Bool) (T : List Bool) (ps : List (List Bool)) (gs : List (List Bool)) : Prop :=
  Exists fun yst : Ty.D (CT (.list (.list .bool))) => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
  Exists fun hh : Nat => Exists fun rest : List Bool =>
    c0 = enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) /\
    yst.2 = revL ps /\ LenT0 T.length ps /\ 0 < gs.length /\
    forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws

/-- answer-map contexts: loop data with an empty or padded candidate. -/
def Cc2P (c : List Bool) : Prop :=
  Exists fun c0 : List Bool => Exists fun y' : List Bool => Exists fun T : List Bool =>
  Exists fun ps : List (List Bool) => Exists fun gs : List (List Bool) =>
    c = enc c0 y' /\ Dat c0 T ps gs /\ (y'.length = 0 \/ pow2 y'.length = T.length)

/-- candidate-map contexts: loop data with seeds tr m, m < |gs|. -/
def CcP (c : List Bool) : Prop :=
  Exists fun c0 : List Bool => Exists fun xs : List (List Bool) => Exists fun T : List Bool =>
  Exists fun ps : List (List Bool) => Exists fun gs : List (List Bool) =>
    c = enc (cList (fun x => x) xs) c0 /\ Dat c0 T ps gs /\
    forall x, x ∈ xs -> Exists fun m : Nat => m < gs.length /\ x = tr m

theorem kb_le (b : Bool) : (KB b).length <= 18 := by
  show (enc (cV (vcB b)) []).length <= 18
  rw [Found.Owf140.enc_len]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Found.Pnp2999.cvB_le b) (Found.Pnp2999.cvB_le b)) (Nat.le_refl 2))
    (Nat.le_refl 0)

/-- **the bottom element of the answer map lies in D00.** -/
theorem hd02_of (c : List Bool) (h : Cc2P c) : D00 (enc c (enc [] [])) :=
  match h with
  | ⟨_, y', T, ps, gs, e, ⟨yst, n, L, l, hh, rest, e0, hy, hL, hg, hsel⟩, hy'⟩ => by
    rw [e, e0]
    have ⟨ws, hs⟩ := hsel 0 hg
    exact d00_of yst ps hy T y' 0 n L l hh gs rest ws hg hs (len0_app T.length ps y' hL hy')

/-- **the bottom element of the candidate map lies in DG0.** -/
theorem hd0_of (Bh2 : PE) (hB : forall k, 18 <= pe Bh2 k) (c : List Bool) (h : CcP c) : DG0 Cc2P Bh2 (inner (enc c (enc [] []))) :=
  match h with
  | ⟨c0, xs, T, ps, gs, e, hd, hx⟩ => by
    rw [e, inner_val]
    refine ⟨enc c0 [], xs, rfl, ⟨c0, [], T, ps, gs, rfl, hd, Or.inl rfl⟩, fun x hxs => ?_, fun x _ =>
      Nat.le_trans (kb_le _) (hB _)⟩
    match hd, hx x hxs with
    | ⟨yst, n, L, l, hh, rest, e0, hy, hL, _, hsel⟩, ⟨m, hm, ex⟩ =>
      rw [e0, ex]
      have ⟨ws, hs⟩ := hsel m hm
      exact d00_of yst ps hy T [] m n L l hh gs rest ws hm hs (len0_app T.length ps [] hL (Or.inl rfl))

end Found.Pnp3178

#print axioms Found.Pnp3178.d00_of
#print axioms Found.Pnp3178.kb_le
#print axioms Found.Pnp3178.hd02_of
#print axioms Found.Pnp3178.hd0_of
