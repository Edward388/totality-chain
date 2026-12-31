/-
  T330 piece 3308. found/Pnp3308 -- chain 3, step C3-7 s4 (18t-11e): window 4's modulus list msOf Gl Bd D N
  (AccSumFold) as a TL term. msOf runs over the layers from the top and carries the degree D and the norm N forward,
  so msOfT runs a natrec over the number of layers with the state (layers left, bounds left, D, N, moduli so far)
  (stepM, den_stepMT): one step puts sqNat (k+1) (depth2 N) after the moduli and moves D and N as msOf does. The TL
  terms for sqNat (sqNatT), depth2 (depth2T), aN (aNT), hdB (hdBT) and tlB (tlBT) carry their meanings; after as many
  steps as there are layers the moduli are out ++ msOf Gl Bd D N (iter_ms), so den_msOfT.
    * sqNatT, den_sqNatT, depth2T, den_depth2T, aNT, den_aNT, hdBT, den_hdBT, tlBT, den_tlBT, den_fstHdB, den_sndHdB, msTy, dGL, stepMT,
      stepM, den_stepMT, nrec_shift, app_assoc_n, iter_ms, msOfT, den_msOfT.
  CIC dependence: none.
-/
import found.Pnp3307
import lib.acc.AccSymClosedMD
namespace Found.Pnp3308
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2987 (nrec_congr)
open Found.Pnp2989 (appT den_app lenT den_len hdT tlT)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT depthT den_depthT)
open Found.Pnp3307 (powNT den_powNT)
open Found.Pnp3306 (glTy encGL)
open LibAccLayerC (LG)

variable {G : List Ty}

/-- sqNat m j: square j times. -/
def sqNatT (m j : Tm G .nat) : Tm G .nat := .natrec j m (mulT (.var .z) (.var .z))

theorem sq_nrec (m : Nat) : forall j : Nat, nrec m (fun _ a => Nat.mul a a) j = LibAccEvalI.sqNat m j
  | 0 => rfl
  | j + 1 => congrArg (fun a => Nat.mul a a) (sq_nrec m j)

theorem den_sqNatT (m j : Tm G .nat) (r : Env G) : den (sqNatT m j) r = LibAccEvalI.sqNat (den m r) (den j r) :=
  (nrec_congr (den m r) _ (fun _ a => Nat.mul a a)
    (fun i a => den_mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z) (Env.cons (t := .nat) a (Env.cons (t := .nat) i r)))
    (den j r)).trans (sq_nrec (den m r) (den j r))

/-- depth2 N = depth (depth (2 N)). -/
def depth2T (N : Tm G .nat) : Tm G .nat := depthT (depthT (mulT (numT 2) N))

theorem den_depth2T (N : Tm G .nat) (r : Env G) : den (depth2T N) r = LibAccDepth2.depth2 (den N r) := by
  show den (depthT (depthT (mulT (numT 2) N))) r = LibAccAmpDepth.depth (LibAccAmpDepth.depth (Nat.mul 2 (den N r)))
  rw [den_depthT, den_depthT, den_mulT, den_numT]

/-- aN j n: n, then 3 a^2 + 2 a^3, j times. -/
def aNT (j n : Tm G .nat) : Tm G .nat :=
  .natrec j n (addT (mulT (numT 3) (mulT (.var .z) (.var .z))) (mulT (numT 2) (mulT (mulT (.var .z) (.var .z)) (.var .z))))

theorem aN_nrec (n : Nat) : forall j : Nat,
    nrec n (fun _ a => Nat.add (Nat.mul 3 (Nat.mul a a)) (Nat.mul 2 (Nat.mul (Nat.mul a a) a))) j = LibAccFoldI.aN j n
  | 0 => rfl
  | j + 1 => congrArg (fun a => Nat.add (Nat.mul 3 (Nat.mul a a)) (Nat.mul 2 (Nat.mul (Nat.mul a a) a))) (aN_nrec n j)

theorem den_aNT (j n : Tm G .nat) (r : Env G) : den (aNT j n) r = LibAccFoldI.aN (den j r) (den n r) := by
  have hs : forall (i a : Nat), den (addT (mulT (numT 3) (mulT (.var .z) (.var .z))) (mulT (numT 2) (mulT (mulT (.var .z) (.var .z)) (.var .z))))
      (Env.cons (t := .nat) a (Env.cons (t := .nat) i r)) =
      Nat.add (Nat.mul 3 (Nat.mul a a)) (Nat.mul 2 (Nat.mul (Nat.mul a a) a)) := by
    intro i a
    rw [den_add, den_mulT, den_mulT, den_numT, den_mulT, den_mulT, den_numT, den_mulT]
    rfl
  exact (nrec_congr (den n r) _ _ hs (den j r)).trans (aN_nrec (den n r) (den j r))

/-- hdB and tlB on a list of pairs. -/
def hdBT (b : Tm G (.list (.prod .nat .nat))) : Tm G (.prod .nat .nat) := hdT (.pair .zero (.succ .zero)) b
def tlBT (b : Tm G (.list (.prod .nat .nat))) : Tm G (.list (.prod .nat .nat)) := tlT b

theorem den_hdBT (b : Tm G (.list (.prod .nat .nat))) (r : Env G) : den (hdBT b) r = LibAccDepthBd.hdB (den b r) := by
  show lcase ((0 : Nat), (1 : Nat)) (fun x _ => x) (den b r) = _
  cases den b r <;> rfl

theorem den_tlBT (b : Tm G (.list (.prod .nat .nat))) (r : Env G) : den (tlBT b) r = LibAccDepthBd.tlB (den b r) := by
  show lcase [] (fun _ tl => tl) (den b r) = _
  cases den b r <;> rfl

theorem den_fstHdB (b : Tm G (.list (.prod .nat .nat))) (r : Env G) : den (.fst (hdBT b)) r = (LibAccDepthBd.hdB (den b r)).1 :=
  congrArg Prod.fst (den_hdBT b r)

theorem den_sndHdB (b : Tm G (.list (.prod .nat .nat))) (r : Env G) : den (.snd (hdBT b)) r = (LibAccDepthBd.hdB (den b r)).2 :=
  congrArg Prod.snd (den_hdBT b r)

/-- the state: (layers left, bounds left, D, N, moduli so far). -/
def msTy : Ty := .prod (.list glTy) (.prod (.list (.prod .nat .nat)) (.prod .nat (.prod .nat (.list .nat))))

def dGL : Tm G glTy := .pair .nil (.pair .zero (.pair .zero .zero))

/-- one step of msOf on the state. -/
def stepMT : Tm (msTy :: .nat :: G) msTy :=
  .pair (tlT (.fst (.var .z)))
    (.pair (tlBT (.fst (.snd (.var .z))))
      (.pair (mulT (.fst (.snd (.snd (.var .z))))
          (mulT (powNT (numT 3) (depth2T (.fst (.snd (.snd (.snd (.var .z))))))) (.fst (hdBT (.fst (.snd (.var .z)))))))
        (.pair (mulT (.fst (.snd (.snd (.snd (.var .z)))))
            (powNT (aNT (depth2T (.fst (.snd (.snd (.snd (.var .z)))))) (.snd (hdBT (.fst (.snd (.var .z))))))
              (.fst (.snd (.snd (.var .z))))))
          (appT (.snd (.snd (.snd (.snd (.var .z)))))
            (.cons (sqNatT (.succ (.fst (.snd (hdT dGL (.fst (.var .z))))))
              (depth2T (.fst (.snd (.snd (.snd (.var .z))))))) .nil)))))

def stepM (s : Ty.D msTy) : Ty.D msTy :=
  (lcase [] (fun _ tl => tl) s.1,
    (LibAccDepthBd.tlB s.2.1,
      (Nat.mul s.2.2.1 (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 s.2.2.2.1)) (LibAccDepthBd.hdB s.2.1).1),
        (Nat.mul s.2.2.2.1 (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 s.2.2.2.1) (LibAccDepthBd.hdB s.2.1).2) s.2.2.1),
          List.append s.2.2.2.2
            [LibAccEvalI.sqNat (Nat.succ (lcase ((([] : List (Ty.D Found.Pnp3304.lgTy)), ((0 : Nat), ((0 : Nat), (0 : Nat)))) : Ty.D glTy) (fun x _ => x) s.1).2.1)
              (LibAccDepth2.depth2 s.2.2.2.1)]))))

theorem den_stepMT (s : Ty.D msTy) (i : Nat) (r : Env G) :
    den (stepMT (G := G)) (Env.cons (t := msTy) s (Env.cons (t := .nat) i r)) = stepM s := by
  show (den (tlT (G := msTy :: .nat :: G) (.fst (.var .z))) _,
    (den (tlBT (G := msTy :: .nat :: G) (.fst (.snd (.var .z)))) _, (den (mulT (G := msTy :: .nat :: G) _ _) _,
      (den (mulT (G := msTy :: .nat :: G) _ _) _, den (appT (G := msTy :: .nat :: G) _ _) _)))) = _
  rw [den_tlBT, den_mulT, den_mulT, den_powNT, den_numT, den_depth2T, den_fstHdB, den_mulT, den_powNT, den_aNT,
    den_depth2T, den_sndHdB, den_app]
  show (_, (_, (_, (_, List.append _ [den (sqNatT (G := msTy :: .nat :: G) _ _) _])))) = _
  rw [den_sqNatT, den_depth2T]
  rfl

theorem nrec_shift {A : Type} (f : A -> A) : forall (n : Nat) (s : A), nrec s (fun _ x => f x) (n + 1) = nrec (f s) (fun _ x => f x) n
  | 0, _ => rfl
  | n + 1, s => congrArg f (nrec_shift f n s)

theorem app_assoc_n : forall (x y z : List Nat), List.append (List.append x y) z = List.append x (List.append y z)
  | [], _, _ => rfl
  | b :: x, y, z => congrArg (b :: ·) (app_assoc_n x y z)

theorem iter_ms : forall (Gl : List (List LG × Nat × Nat × Nat)) (Bd : List (Nat × Nat)) (D N : Nat) (out : List Nat),
    (nrec ((Gl.map encGL, (Bd, (D, (N, out)))) : Ty.D msTy) (fun _ x => stepM x) Gl.length).2.2.2.2 =
      List.append out (LibAccSumFold.msOf Gl Bd D N)
  | [], _, _, _, out => (app_nil out).symm
  | (gs, k, n, t) :: Gl, Bd, D, N, out =>
    (congrArg (fun s : Ty.D msTy => s.2.2.2.2) (nrec_shift stepM Gl.length ((((gs, k, n, t) :: Gl).map encGL, (Bd, (D, (N, out)))) : Ty.D msTy))).trans
      ((iter_ms Gl (LibAccDepthBd.tlB Bd) (Nat.mul D (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 N)) (LibAccDepthBd.hdB Bd).1))
        (Nat.mul N (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 N) (LibAccDepthBd.hdB Bd).2) D))
        (List.append out [LibAccEvalI.sqNat (Nat.succ k) (LibAccDepth2.depth2 N)])).trans (app_assoc_n _ _ _))
where
  app_nil : forall l : List Nat, List.append l [] = l
    | [] => rfl
    | a :: l => congrArg (a :: ·) (app_nil l)

/-- **window 4's modulus list as a TL term.** -/
def msOfT (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) : Tm G (.list .nat) :=
  .snd (.snd (.snd (.snd (.natrec (lenT Gt) (.pair Gt (.pair Bt (.pair Dt (.pair Nt .nil)))) stepMT))))

theorem den_msOfT (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G)
    (Gl : List (List LG × Nat × Nat × Nat)) (hG : den Gt r = Gl.map encGL) :
    den (msOfT Gt Bt Dt Nt) r = LibAccSumFold.msOf Gl (den Bt r) (den Dt r) (den Nt r) := by
  have e := nrec_congr (A := Ty.D msTy) ((den Gt r, (den Bt r, (den Dt r, (den Nt r, [])))))
    (fun i s => den (stepMT (G := G)) (Env.cons (t := msTy) s (Env.cons (t := .nat) i r))) (fun _ s => stepM s)
    (fun i s => den_stepMT s i r) (den (lenT Gt) r)
  refine (congrArg (fun s : Ty.D msTy => s.2.2.2.2) e).trans ?_
  rw [den_len, hG, map_len' encGL Gl]
  exact iter_ms Gl (den Bt r) (den Dt r) (den Nt r) []
where
  map_len' {A B : Type} (f : A -> B) : forall l : List A, (l.map f).length = l.length
    | [] => rfl
    | _ :: l => congrArg Nat.succ (map_len' f l)

end Found.Pnp3308

#print axioms Found.Pnp3308.sq_nrec
#print axioms Found.Pnp3308.den_sqNatT
#print axioms Found.Pnp3308.den_depth2T
#print axioms Found.Pnp3308.aN_nrec
#print axioms Found.Pnp3308.den_aNT
#print axioms Found.Pnp3308.den_hdBT
#print axioms Found.Pnp3308.den_tlBT
#print axioms Found.Pnp3308.den_fstHdB
#print axioms Found.Pnp3308.den_sndHdB
#print axioms Found.Pnp3308.den_stepMT
#print axioms Found.Pnp3308.nrec_shift
#print axioms Found.Pnp3308.app_assoc_n
#print axioms Found.Pnp3308.iter_ms
#print axioms Found.Pnp3308.den_msOfT
