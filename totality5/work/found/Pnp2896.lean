/-
  T330 piece 2896. found/Pnp2896 -- cell 3, step C2c-1: the starting table by splitting the term list.
  The table insL L k of lib/acc/AccZetaTree (every AND term inserted at its mask) is built level by level: fl0 j B and fl1 j B
  are the terms of B without and with variable j; one split pass sp j replaces every block B by fl0 j B, fl1 j B; after
  the passes for variables 0, ..., k - 1 (sps k 0 [L]) the block lengths, left to right, are the leaves of insL L k
  (flat_insL). The tree insO k i L splits on the variables i, i + 1, ... and equals insL L k at i = 0 (insO_insL). The
  passes keep the total number of terms (tot_sps) and double the number of blocks (len_sps). For a full tree the one-word
  leaf table of Pnp2894 is the list of the leaves (subs_leaves).
    * fl0, fl1, insO, insO_nil, insO_cons, insO_insL, sp, sps, lens, sp_app, sps_app, lens_app, flat_insO, flat_insL,
      tot, len_fl, tot_sp, tot_sps, len_sp, len_sps, sng, subs_leaves.
  CIC dependence: none.
-/
import found.Pnp2895
import lib.Semi
namespace Found.Pnp2896
set_option autoImplicit false
open LibAccZetaTree (BT Full zeroT incAt insL maskOf)
open LibAccPrimeList (memB)
open LibAccLayerC (varsFrom)
open Found.Pnp2874 (flat len_app)
open Found.Pnp2875 (fz subsD mapL)
open Found.Pnp2893 (pw2)

/-- the terms without variable j. -/
def fl0 (j : Nat) : List (List Nat) -> List (List Nat)
  | [] => []
  | ms :: L => match memB j ms with
    | true => fl0 j L
    | false => ms :: fl0 j L

/-- the terms with variable j. -/
def fl1 (j : Nat) : List (List Nat) -> List (List Nat)
  | [] => []
  | ms :: L => match memB j ms with
    | true => ms :: fl1 j L
    | false => fl1 j L

theorem fl0_f (j : Nat) (ms : List Nat) (L : List (List Nat)) (h : memB j ms = false) : fl0 j (ms :: L) = ms :: fl0 j L := by
  show (match memB j ms with | true => fl0 j L | false => ms :: fl0 j L) = _
  rw [h]
theorem fl0_t (j : Nat) (ms : List Nat) (L : List (List Nat)) (h : memB j ms = true) : fl0 j (ms :: L) = fl0 j L := by
  show (match memB j ms with | true => fl0 j L | false => ms :: fl0 j L) = _
  rw [h]
theorem fl1_f (j : Nat) (ms : List Nat) (L : List (List Nat)) (h : memB j ms = false) : fl1 j (ms :: L) = fl1 j L := by
  show (match memB j ms with | true => ms :: fl1 j L | false => fl1 j L) = _
  rw [h]
theorem fl1_t (j : Nat) (ms : List Nat) (L : List (List Nat)) (h : memB j ms = true) : fl1 j (ms :: L) = ms :: fl1 j L := by
  show (match memB j ms with | true => ms :: fl1 j L | false => fl1 j L) = _
  rw [h]

/-- the table splitting on the variables i, i + 1, ... -/
def insO : Nat -> Nat -> List (List Nat) -> BT
  | 0, _, L => .leaf L.length
  | k + 1, i, L => .node (insO k (i + 1) (fl0 i L)) (insO k (i + 1) (fl1 i L))

theorem insO_nil : forall (k i : Nat), insO k i [] = zeroT k
  | 0, _ => rfl
  | k + 1, i => by
    show BT.node (insO k (i + 1) []) (insO k (i + 1) []) = BT.node (zeroT k) (zeroT k)
    rw [insO_nil k (i + 1)]

theorem insO_cons : forall (k i : Nat) (ms : List Nat) (L : List (List Nat)),
    insO k i (ms :: L) = incAt (insO k i L) (varsFrom (fun j => memB j ms) i k)
  | 0, _, _, _ => rfl
  | k + 1, i, ms, L => by
    show BT.node (insO k (i + 1) (fl0 i (ms :: L))) (insO k (i + 1) (fl1 i (ms :: L))) =
      incAt (BT.node (insO k (i + 1) (fl0 i L)) (insO k (i + 1) (fl1 i L)))
        (memB i ms :: varsFrom (fun j => memB j ms) (i + 1) k)
    cases hm : memB i ms with
    | false =>
      rw [fl0_f i ms L hm, fl1_f i ms L hm, insO_cons k (i + 1) ms (fl0 i L)]
      rfl
    | true =>
      rw [fl0_t i ms L hm, fl1_t i ms L hm, insO_cons k (i + 1) ms (fl1 i L)]
      rfl

theorem insO_insL : forall (L : List (List Nat)) (k : Nat), insO k 0 L = insL L k
  | [], k => insO_nil k 0
  | ms :: L, k => by
    rw [insO_cons k 0 ms L, insO_insL L k]
    rfl

/-- one split pass on variable j. -/
def sp (j : Nat) : List (List (List Nat)) -> List (List (List Nat))
  | [] => []
  | B :: bs => fl0 j B :: fl1 j B :: sp j bs

/-- the passes on the variables i, ..., i + k - 1. -/
def sps : Nat -> Nat -> List (List (List Nat)) -> List (List (List Nat))
  | 0, _, bs => bs
  | k + 1, i, bs => sps k (i + 1) (sp i bs)

def lens : List (List (List Nat)) -> List Nat
  | [] => []
  | B :: bs => B.length :: lens bs

theorem sp_app (j : Nat) : forall (A B : List (List (List Nat))), sp j (A ++ B) = sp j A ++ sp j B
  | [], _ => rfl
  | a :: A, B => congrArg (fun t => fl0 j a :: fl1 j a :: t) (sp_app j A B)

theorem sps_app : forall (k i : Nat) (A B : List (List (List Nat))), sps k i (A ++ B) = sps k i A ++ sps k i B
  | 0, _, _, _ => rfl
  | k + 1, i, A, B => by
    show sps k (i + 1) (sp i (A ++ B)) = sps k (i + 1) (sp i A) ++ sps k (i + 1) (sp i B)
    rw [sp_app i A B, sps_app k (i + 1)]

theorem lens_app : forall (A B : List (List (List Nat))), lens (A ++ B) = lens A ++ lens B
  | [], _ => rfl
  | a :: A, B => congrArg (List.cons a.length) (lens_app A B)

theorem flat_insO : forall (k i : Nat) (L : List (List Nat)), flat (insO k i L) = lens (sps k i [L])
  | 0, _, _ => rfl
  | k + 1, i, L => by
    show flat (insO k (i + 1) (fl0 i L)) ++ flat (insO k (i + 1) (fl1 i L)) = lens (sps k (i + 1) ([fl0 i L] ++ [fl1 i L]))
    rw [sps_app k (i + 1), lens_app, flat_insO k (i + 1) (fl0 i L), flat_insO k (i + 1) (fl1 i L)]

/-- **The leaves of the starting table are the block lengths after the split passes.** -/
theorem flat_insL (L : List (List Nat)) (k : Nat) : flat (insL L k) = lens (sps k 0 [L]) := by
  rw [← insO_insL L k]
  exact flat_insO k 0 L

/-- the total number of terms. -/
def tot : List (List (List Nat)) -> Nat
  | [] => 0
  | B :: bs => B.length + tot bs

theorem len_fl (j : Nat) : forall (B : List (List Nat)), (fl0 j B).length + (fl1 j B).length = B.length
  | [] => rfl
  | ms :: B => by
    cases hm : memB j ms with
    | false =>
      rw [fl0_f j ms B hm, fl1_f j ms B hm]
      show ((fl0 j B).length + 1) + (fl1 j B).length = B.length + 1
      rw [Nat.add_right_comm, len_fl j B]
    | true =>
      rw [fl0_t j ms B hm, fl1_t j ms B hm]
      show (fl0 j B).length + ((fl1 j B).length + 1) = B.length + 1
      rw [← Nat.add_assoc, len_fl j B]

theorem tot_sp (j : Nat) : forall (bs : List (List (List Nat))), tot (sp j bs) = tot bs
  | [] => rfl
  | B :: bs => by
    show (fl0 j B).length + ((fl1 j B).length + tot (sp j bs)) = B.length + tot bs
    rw [← Nat.add_assoc, len_fl j B, tot_sp j bs]

theorem tot_sps : forall (k i : Nat) (bs : List (List (List Nat))), tot (sps k i bs) = tot bs
  | 0, _, _ => rfl
  | k + 1, i, bs => (tot_sps k (i + 1) (sp i bs)).trans (tot_sp i bs)

theorem len_sp (j : Nat) : forall (bs : List (List (List Nat))), (sp j bs).length = bs.length + bs.length
  | [] => rfl
  | _ :: bs => by
    show (sp j bs).length + 1 + 1 = (bs.length + 1) + (bs.length + 1)
    rw [len_sp j bs]
    generalize bs.length = q
    lib_nat

theorem len_sps : forall (k i : Nat) (bs : List (List (List Nat))), (sps k i bs).length = bs.length * pw2 k
  | 0, _, bs => (Nat.mul_one bs.length).symm
  | k + 1, i, bs => by
    show (sps k (i + 1) (sp i bs)).length = bs.length * (pw2 k + pw2 k)
    rw [len_sps k (i + 1) (sp i bs), len_sp i bs]
    generalize bs.length = q
    generalize pw2 k = P
    lib_nat

/-- one-element lists. -/
def sng : List Nat -> List (List Nat)
  | [] => []
  | v :: vs => [v] :: sng vs

theorem sng_app : forall (a b : List Nat), sng (a ++ b) = sng a ++ sng b
  | [], _ => rfl
  | v :: a, b => congrArg (List.cons [v]) (sng_app a b)

theorem mapL_app (f : BT -> List Nat) : forall (a b : List BT), mapL f (a ++ b) = mapL f a ++ mapL f b
  | [], _ => rfl
  | t :: a, b => congrArg (List.cons (f t)) (mapL_app f a b)

/-- **For a full tree the one-word leaf table is the list of the leaves.** -/
theorem subs_leaves : forall (k : Nat) (t : BT), Full k t -> mapL fz (subsD k t) = sng (flat t)
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | k + 1, .node a b, h => by
    show mapL fz (subsD k a ++ subsD k b) = sng (flat a ++ flat b)
    rw [mapL_app, sng_app, subs_leaves k a h.1, subs_leaves k b h.2]

end Found.Pnp2896

#print axioms Found.Pnp2896.fl0_f
#print axioms Found.Pnp2896.fl0_t
#print axioms Found.Pnp2896.fl1_f
#print axioms Found.Pnp2896.fl1_t
#print axioms Found.Pnp2896.insO_nil
#print axioms Found.Pnp2896.insO_cons
#print axioms Found.Pnp2896.insO_insL
#print axioms Found.Pnp2896.sp_app
#print axioms Found.Pnp2896.sps_app
#print axioms Found.Pnp2896.lens_app
#print axioms Found.Pnp2896.flat_insO
#print axioms Found.Pnp2896.flat_insL
#print axioms Found.Pnp2896.len_fl
#print axioms Found.Pnp2896.tot_sp
#print axioms Found.Pnp2896.tot_sps
#print axioms Found.Pnp2896.len_sp
#print axioms Found.Pnp2896.len_sps
#print axioms Found.Pnp2896.sng_app
#print axioms Found.Pnp2896.mapL_app
#print axioms Found.Pnp2896.subs_leaves
