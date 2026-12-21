/-
  T330 piece 2204. found/Pnp2204 -- the advice-bit language on a well-formed input is the shared body5
  (4th cell, hNo step H10: lib/acc/AccL5Core is window 4's standalone copy of the definitions of
  Pnp2180-2200; each copy equals its original, so L5 on encU is LibAccL5Core.body5, which window 4
  identifies with the body of L' in lib/acc/AccL5Bridge).

  Each definition of this chain equals its copy in AccL5Core by induction on its recursion
  (getI_eq ... allBits_eq). walk, agrH and anyS with pointwise equal functions agree (walk_eq2, agrH_eq2,
  anyS_eq2). So bitG5 and chkB5 equal their copies, and L5 (encU ...) = body5 ... (l5_body5).
    * getI_eq, lkI_eq, evI_eq, cfIL_eq, md_eq, dv_eq, binT_eq, dotB_eq, walk_eq2, eqb_eq, eqbB_eq, bitAt_eq,
      agrH_eq2, agreeB_eq, valM_eq, anyS_eq2, rvO_eq, mapC_eq, allBits_eq, vG5_eq, bitG5_eq, chkB5_eq, l5_body5.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2200
import lib.acc.AccL5Core

namespace Found.Pnp2204

set_option autoImplicit false

theorem getI_eq {T : Type} (z : T) : forall (l : List T) (i : Nat), Found.Pnp2186.getI z l i = LibAccL5Core.getI z l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => getI_eq z l i

theorem lkI_eq (T : List (List Nat)) (a b : Nat) : Found.Pnp2186.lkI T a b = LibAccL5Core.lkI T a b := by
  unfold Found.Pnp2186.lkI LibAccL5Core.lkI
  rw [getI_eq, getI_eq]

theorem evI_eq (ta tm : List (List Nat)) (i0 x : Nat) : forall p : List Nat,
    Found.Pnp2186.evI ta tm i0 x p = LibAccL5Core.evI ta tm i0 x p
  | [] => rfl
  | c :: p => by
    show Found.Pnp2186.lkI ta c (Found.Pnp2186.lkI tm x (Found.Pnp2186.evI ta tm i0 x p)) =
      LibAccL5Core.lkI ta c (LibAccL5Core.lkI tm x (LibAccL5Core.evI ta tm i0 x p))
    rw [evI_eq ta tm i0 x p, lkI_eq, lkI_eq]

theorem cfIL_eq (i0 i1 : Nat) : forall z : List Bool, Found.Pnp2186.cfIL i0 i1 z = LibAccL5Core.cfIL i0 i1 z
  | [] => rfl
  | true :: z => congrArg (List.cons i1) (cfIL_eq i0 i1 z)
  | false :: z => congrArg (List.cons i0) (cfIL_eq i0 i1 z)

theorem md_eq (n : Nat) : forall a : Nat, Found.Pnp2187.md n a = LibAccL5Core.md n a
  | 0 => rfl
  | a + 1 => by
    show cond (Nat.beq (Found.Pnp2187.md n a + 1) n) 0 (Found.Pnp2187.md n a + 1) =
      cond (Nat.beq (LibAccL5Core.md n a + 1) n) 0 (LibAccL5Core.md n a + 1)
    rw [md_eq n a]

theorem dv_eq (n : Nat) : forall a : Nat, Found.Pnp2187.dv n a = LibAccL5Core.dv n a
  | 0 => rfl
  | a + 1 => by
    show cond (Nat.beq (Found.Pnp2187.md n a + 1) n) (Found.Pnp2187.dv n a + 1) (Found.Pnp2187.dv n a) =
      cond (Nat.beq (LibAccL5Core.md n a + 1) n) (LibAccL5Core.dv n a + 1) (LibAccL5Core.dv n a)
    rw [md_eq n a, dv_eq n a]

theorem bitN_eq : forall n : Nat, Found.Pnp2187.bitN n = LibAccL5Core.bitN n
  | 0 => rfl
  | _ + 1 => rfl

theorem binT_eq : forall (t v : Nat), Found.Pnp2187.binT t v = LibAccL5Core.binT t v
  | 0, _ => rfl
  | t + 1, v => by
    show Found.Pnp2187.bitN (Found.Pnp2187.md 2 v) :: Found.Pnp2187.binT t (Found.Pnp2187.dv 2 v) =
      LibAccL5Core.bitN (LibAccL5Core.md 2 v) :: LibAccL5Core.binT t (LibAccL5Core.dv 2 v)
    rw [md_eq, dv_eq, bitN_eq, binT_eq t]

theorem dotB_eq : forall (a b : List Bool), Found.Pnp2188.dotB a b = LibAccL5Core.dotB a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: as, y :: ys => by
    show xor (x && y) (Found.Pnp2188.dotB as ys) = xor (x && y) (LibAccL5Core.dotB as ys)
    rw [dotB_eq as ys]

theorem walk_eq2 (B : Nat) (v v' : Nat -> Nat -> Bool) (hv : forall s j, v s j = v' s j) :
    forall (c s i : Nat), Found.Pnp2189.walk B v s c i = LibAccL5Core.walk B v' s c i
  | 0, _, _ => rfl
  | c + 1, s, i => by
    unfold Found.Pnp2189.walk LibAccL5Core.walk
    cases Nat.decLt i B with
    | isTrue _ => exact hv s i
    | isFalse _ => exact walk_eq2 B v v' hv c (s + 1) (i - B)

theorem eqb_eq (a b : Bool) : Found.Pnp2192.eqb a b = LibAccL5Core.eqb a b := by cases a <;> cases b <;> rfl

theorem eqbB_eq (a b : Bool) : Found.Pnp2192.eqbB a b = LibAccL5Core.eqbB a b := by cases a <;> cases b <;> rfl

theorem bitAt_eq : forall (l : List Bool) (k : Nat), Found.Pnp2192.bitAt l k = LibAccL5Core.bitAt l k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => bitAt_eq l k

theorem agrH_eq2 (f g f' g' : Nat -> Bool) (hf : forall j, f j = f' j) (hg : forall j, g j = g' j) :
    forall (s n : Nat), Found.Pnp2192.agrH f g s n = LibAccL5Core.agrH f' g' s n
  | _, 0 => rfl
  | s, n + 1 => by
    show Found.Pnp2192.eqb (f s) (g s) + Found.Pnp2192.agrH f g (s + 1) n = LibAccL5Core.eqb (f' s) (g' s) + LibAccL5Core.agrH f' g' (s + 1) n
    rw [hf s, hg s, eqb_eq, agrH_eq2 f g f' g' hf hg (s + 1) n]

theorem agreeB_eq : forall (A : List Nat) (bs z : List Bool), Found.Pnp2193.agreeB A bs z = LibAccL5Core.agreeB A bs z
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | i :: A, b :: bs, z => by
    show (Found.Pnp2192.eqbB b (Found.Pnp2192.bitAt z i) && Found.Pnp2193.agreeB A bs z) =
      (LibAccL5Core.eqbB b (LibAccL5Core.bitAt z i) && LibAccL5Core.agreeB A bs z)
    rw [eqbB_eq, bitAt_eq, agreeB_eq A bs z]

theorem valM_eq : forall l : List Bool, Found.Pnp2195.valM l = LibAccL5Core.valM l
  | [] => rfl
  | true :: l => by
    show 1 * 2 ^ l.length + Found.Pnp2195.valM l = 1 * 2 ^ l.length + LibAccL5Core.valM l
    rw [valM_eq l]
  | false :: l => by
    show 0 * 2 ^ l.length + Found.Pnp2195.valM l = 0 * 2 ^ l.length + LibAccL5Core.valM l
    rw [valM_eq l]

theorem anyS_eq2 (c c' : List Bool -> Bool) (hc : forall w, c w = c' w) :
    forall l : List (List Bool), Found.Pnp2180.anyS c l = LibAccL5Core.anyS c' l
  | [] => rfl
  | w :: l => by
    show (c w || Found.Pnp2180.anyS c l) = (c' w || LibAccL5Core.anyS c' l)
    rw [hc w, anyS_eq2 c c' hc l]

theorem rvO_eq : forall (r a : List Bool), Found.Pnp2184.rvO r a = LibAccL5Core.rvO r a
  | [], _ => rfl
  | c :: r, a => rvO_eq r (c :: a)

theorem mapC_eq (b : Bool) : forall l : List (List Bool), Found.Pnp8.mapC b l = LibAccL5Core.mapC b l
  | [] => rfl
  | p :: l => congrArg (List.cons (b :: p)) (mapC_eq b l)

theorem allBits_eq : forall n : Nat, Found.Pnp8.allBits n = LibAccL5Core.allBits n
  | 0 => rfl
  | n + 1 => by
    show Found.Pnp8.mapC false (Found.Pnp8.allBits n) ++ Found.Pnp8.mapC true (Found.Pnp8.allBits n) =
      LibAccL5Core.mapC false (LibAccL5Core.allBits n) ++ LibAccL5Core.mapC true (LibAccL5Core.allBits n)
    rw [mapC_eq, mapC_eq, allBits_eq n]

theorem vG5_eq (t : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (r j : Nat) :
    Found.Pnp2199.vG5 t ta tm i0 i1 z r j = LibAccL5Core.vG5 t ta tm i0 i1 z r j := by
  unfold Found.Pnp2199.vG5 LibAccL5Core.vG5
  rw [binT_eq, rvO_eq, evI_eq, cfIL_eq, binT_eq, dotB_eq]

theorem bitG5_eq (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (i : Nat) :
    Found.Pnp2199.bitG5 t N B ta tm i0 i1 z i = LibAccL5Core.bitG5 t N B ta tm i0 i1 z i :=
  walk_eq2 B _ _ (fun r j => vG5_eq t ta tm i0 i1 z r j) N 0 i

theorem chkB5_eq (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs z : List Bool) :
    Found.Pnp2200.chkB5 t N B ta tm i0 i1 tg K A bs z = LibAccL5Core.chkB5 t N B ta tm i0 i1 tg K A bs z := by
  unfold Found.Pnp2200.chkB5 LibAccL5Core.chkB5
  rw [agrH_eq2 _ _ _ _ (fun i => bitG5_eq t N B ta tm i0 i1 z i) (fun j => bitAt_eq tg j), agreeB_eq]

/-- L5 on a well-formed input is the shared body5. -/
theorem l5_body5 (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) (hA : ta.length = N) (hwA : Found.Pnp2198.WfT N ta) (hM : tm.length = N)
    (hwM : Found.Pnp2198.WfT N tm)
    (hTA : forall a b, a < N -> b < N -> Found.Pnp2186.lkI ta a b < N)
    (hTM : forall a b, a < N -> b < N -> Found.Pnp2186.lkI tm a b < N) (h0 : i0 < N) (h1 : i1 < N)
    (hm : 2 ^ jb.length <= (Found.Pnp2198.encU t N B ta tm i0 i1 tg K A bs jb).length) :
    Found.Pnp2197.L5 (Found.Pnp2198.encU t N B ta tm i0 i1 tg K A bs jb) = LibAccL5Core.body5 t N B ta tm i0 i1 tg K A bs jb := by
  rw [Found.Pnp2200.l5_u t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM hTA hTM h0 h1 hm]
  unfold LibAccL5Core.body5
  rw [allBits_eq]
  exact anyS_eq2 _ _ (fun z => by rw [chkB5_eq, bitAt_eq, valM_eq]) _

end Found.Pnp2204
#print axioms Found.Pnp2204.getI_eq
#print axioms Found.Pnp2204.lkI_eq
#print axioms Found.Pnp2204.evI_eq
#print axioms Found.Pnp2204.cfIL_eq
#print axioms Found.Pnp2204.md_eq
#print axioms Found.Pnp2204.dv_eq
#print axioms Found.Pnp2204.bitN_eq
#print axioms Found.Pnp2204.binT_eq
#print axioms Found.Pnp2204.dotB_eq
#print axioms Found.Pnp2204.walk_eq2
#print axioms Found.Pnp2204.eqb_eq
#print axioms Found.Pnp2204.eqbB_eq
#print axioms Found.Pnp2204.bitAt_eq
#print axioms Found.Pnp2204.agrH_eq2
#print axioms Found.Pnp2204.agreeB_eq
#print axioms Found.Pnp2204.valM_eq
#print axioms Found.Pnp2204.anyS_eq2
#print axioms Found.Pnp2204.rvO_eq
#print axioms Found.Pnp2204.mapC_eq
#print axioms Found.Pnp2204.allBits_eq
#print axioms Found.Pnp2204.vG5_eq
#print axioms Found.Pnp2204.bitG5_eq
#print axioms Found.Pnp2204.chkB5_eq
#print axioms Found.Pnp2204.l5_body5
