/-
  T330 piece 2965. found/Pnp2965 -- cell 3, step C3-7 (s3, VL3): the machine step on bit codes.
  Codes use the pairing enc of Pnp4 only: a value is NIL = enc [] [] or enc (code a) (code b), so every code is a pair
  and nil is the code whose first part is empty. Expressions and frames carry a unary tag tr t in the first part,
  stacks are pair lists ending in NIL, and a state is enc (frames) (values) (cS). The code step stepC P reads the
  first frame tag and the value stack shape with fE, sE, lengths and selE, and builds the next state with enc; it
  is layered (stP, frP, evQ, mkP, ahP, atP, brP, clP) so that each layer is one pattern of fE/sE rewrites. The body
  lookup nthS P j i is a chain of selections over the fixed program. Then stepC P (cS s) = cS (mstep P s) for every
  state s (stepC_ok).
    * NIL, cV, cE, evK, cK, cKs, cVs, cS, nthS, nthS_ok, hdC, tlC, hdC_ok, tlC_ok, evQ, mkP, ahP, atP, brP, clP, frP,
      stP, stepC, stepC_ok and the layer lemmas.
  CIC dependence: none.
-/
import found.Pnp2964
import found.Pnp2945
import lib.Semi
namespace Found.Pnp2965
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf147 (tr_len)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp2963
open Found.Pnp2964

def NIL : List Bool := enc [] []

def cV : V -> List Bool
  | .nil => NIL
  | .cons a b => enc (cV a) (cV b)

def cE : E -> List Bool
  | .x => enc (tr 0) []
  | .nl => enc (tr 1) []
  | .cn a b => enc (tr 2) (enc (cE a) (cE b))
  | .hd e => enc (tr 3) (cE e)
  | .tl e => enc (tr 4) (cE e)
  | .ifn c t f => enc (tr 5) (enc (cE c) (enc (cE t) (cE f)))
  | .call i e => enc (tr 6) (enc (tr i) (cE e))

def evK (ec xc : List Bool) : List Bool := enc (tr 0) (enc ec xc)
def mkK : List Bool := enc (tr 1) []
def ahK : List Bool := enc (tr 2) []
def atK : List Bool := enc (tr 3) []
def brK (tc fc xc : List Bool) : List Bool := enc (tr 4) (enc tc (enc fc xc))
def clK (ic : List Bool) : List Bool := enc (tr 5) ic

def cK : K -> List Bool
  | .ev e x => evK (cE e) (cV x)
  | .mk => mkK
  | .ah => ahK
  | .at => atK
  | .br t f x => brK (cE t) (cE f) (cV x)
  | .cl i => clK (tr i)

def cKs : List K -> List Bool
  | [] => NIL
  | k :: ks => enc (cK k) (cKs ks)

def cVs : List V -> List Bool
  | [] => NIL
  | v :: vs => enc (cV v) (cVs vs)

def cS (s : St) : List Bool := enc (cKs s.1) (cVs s.2)

theorem e_ij (i j : Nat) : (i + 1) + j = i + (j + 1) := by lib_nat
theorem e_ij2 (i j : Nat) : (i + 1) + j = (j + 1) + i := by lib_nat

theorem lt_ij (i j : Nat) : j < (i + 1) + j := by
  rw [e_ij2 i j]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right (j + 1) i)

theorem le_0j (j : Nat) : 0 + j <= j := by
  rw [Nat.zero_add]
  exact Nat.le_refl j

/-- the body lookup: a selection chain over the fixed program. -/
def nthS : List E -> Nat -> Nat -> List Bool
  | [], _, _ => cE .nl
  | e :: P, j, i => selE (cE e) (nthS P (j + 1) i) i j

theorem nthS_ok : forall (P : List E) (j i : Nat), nthS P j (i + j) = cE (nthE P i)
  | [], _, _ => rfl
  | e :: P, j, 0 => sel_le _ _ (0 + j) j (le_0j j)
  | e :: P, j, i + 1 => by
    show selE (cE e) (nthS P (j + 1) ((i + 1) + j)) ((i + 1) + j) j = cE (nthE P i)
    rw [sel_gt _ _ ((i + 1) + j) j (lt_ij i j), e_ij i j]
    exact nthS_ok P (j + 1) i

/-- a selection chain over a fixed list of codes. -/
def selL : List (List Bool) -> Nat -> Nat -> List Bool
  | [], _, _ => []
  | a :: l, j, t => selE a (selL l (j + 1) t) t j

def nthL : List (List Bool) -> Nat -> List Bool
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthL l i

theorem selL_ok : forall (l : List (List Bool)) (j i : Nat), selL l j (i + j) = nthL l i
  | [], _, _ => rfl
  | a :: l, j, 0 => sel_le _ _ (0 + j) j (le_0j j)
  | a :: l, j, i + 1 => by
    show selE a (selL l (j + 1) ((i + 1) + j)) ((i + 1) + j) j = nthL l i
    rw [sel_gt _ _ ((i + 1) + j) j (lt_ij i j), e_ij i j]
    exact selL_ok l (j + 1) i

theorem enc_pos (x w : List Bool) : 0 < (enc x w).length := by
  cases x with
  | nil => exact Nat.zero_lt_succ _
  | cons c x => exact Nat.zero_lt_succ _

theorem nil_pos : 0 < NIL.length := enc_pos [] []

theorem cV_pos : forall v : V, 0 < (cV v).length
  | .nil => nil_pos
  | .cons a b => enc_pos (cV a) (cV b)

theorem cK_pos : forall k : K, 0 < (cK k).length
  | .ev _ _ => enc_pos _ _
  | .mk => enc_pos _ _
  | .ah => enc_pos _ _
  | .at => enc_pos _ _
  | .br _ _ _ => enc_pos _ _
  | .cl _ => enc_pos _ _

/-- head and tail of a value code. -/
def hdC (v : List Bool) : List Bool := selE NIL (fE v) (fE v).length 0
def tlC (v : List Bool) : List Bool := selE NIL (sE v) (fE v).length 0

theorem hdC_ok : forall v : V, hdC (cV v) = cV (hdV v)
  | .nil => sel_le _ _ 0 0 (Nat.le_refl 0)
  | .cons a b => by
    show selE NIL (fE (enc (cV a) (cV b))) (fE (enc (cV a) (cV b))).length 0 = cV a
    rw [fE_enc]
    exact sel_gt _ _ _ 0 (cV_pos a)

theorem tlC_ok : forall v : V, tlC (cV v) = cV (tlV v)
  | .nil => sel_le _ _ 0 0 (Nat.le_refl 0)
  | .cons a b => by
    show selE NIL (sE (enc (cV a) (cV b))) (fE (enc (cV a) (cV b))).length 0 = cV b
    rw [fE_enc, sE_enc]
    exact sel_gt _ _ _ 0 (cV_pos a)

/-- the evaluation frame: the seven expression kinds, ep the payload, xc the argument. -/
def evL (ep xc r v : List Bool) : List (List Bool) :=
  [ enc r (enc xc v),
    enc r (enc NIL v),
    enc (enc (evK (fE ep) xc) (enc (evK (sE ep) xc) (enc mkK r))) v,
    enc (enc (evK ep xc) (enc ahK r)) v,
    enc (enc (evK ep xc) (enc atK r)) v,
    enc (enc (evK (fE ep) xc) (enc (brK (fE (sE ep)) (sE (sE ep)) xc) r)) v,
    enc (enc (evK (sE ep) xc) (enc (clK (fE ep)) r)) v ]

def evQ (p r v : List Bool) : List Bool := selL (evL (sE (fE p)) (sE p) r v) 0 (fE (fE p)).length

def mkP (r v z : List Bool) : List Bool :=
  selE z (selE z (enc r (enc (enc (fE (sE v)) (fE v)) (sE (sE v)))) (fE (sE v)).length 0) (fE v).length 0

def ahP (r v z : List Bool) : List Bool := selE z (enc r (enc (hdC (fE v)) (sE v))) (fE v).length 0
def atP (r v z : List Bool) : List Bool := selE z (enc r (enc (tlC (fE v)) (sE v))) (fE v).length 0

def brP (p r v z : List Bool) : List Bool :=
  selE z (selE (enc (enc (evK (fE p) (sE (sE p))) r) (sE v)) (enc (enc (evK (fE (sE p)) (sE (sE p))) r) (sE v))
    (fE (fE v)).length 0) (fE v).length 0

def clP (P : List E) (p r v z : List Bool) : List Bool :=
  selE z (enc (enc (evK (nthS P 0 p.length) (fE v)) r) (sE v)) (fE v).length 0

def frP (P : List E) (k r v z : List Bool) : List Bool :=
  selL [evQ (sE k) r v, mkP r v z, ahP r v z, atP r v z, brP (sE k) r v z, clP P (sE k) r v z] 0 (fE k).length

def stP (P : List E) (z : List Bool) : List Bool :=
  selE z (frP P (fE (fE z)) (sE (fE z)) (sE z) z) (fE (fE z)).length 0

/-- the code step. -/
def stepC (P : List E) (z : List Bool) : List Bool := stP P z

section
variable (P : List E)

theorem evQ_ok (x : V) (ks : List K) (vs : List V) :
    forall e : E, evQ (enc (cE e) (cV x)) (cKs ks) (cVs vs) = cS (mstep P (.ev e x :: ks, vs))
  | .x => by
    show evQ (enc (enc (tr 0) []) (cV x)) (cKs ks) (cVs vs) = _
    unfold evQ
    rw [fE_enc (enc (tr 0) []) (cV x), sE_enc (enc (tr 0) []) (cV x), fE_enc (tr 0) [], sE_enc (tr 0) [], tr_len]
    exact selL_ok _ 0 0
  | .nl => by
    show evQ (enc (enc (tr 1) []) (cV x)) (cKs ks) (cVs vs) = _
    unfold evQ
    rw [fE_enc (enc (tr 1) []) (cV x), sE_enc (enc (tr 1) []) (cV x), fE_enc (tr 1) [], sE_enc (tr 1) [], tr_len]
    exact selL_ok _ 0 1
  | .cn a b => by
    show evQ (enc (enc (tr 2) (enc (cE a) (cE b))) (cV x)) (cKs ks) (cVs vs) = _
    unfold evQ
    rw [fE_enc (enc (tr 2) (enc (cE a) (cE b))) (cV x), sE_enc (enc (tr 2) (enc (cE a) (cE b))) (cV x),
      fE_enc (tr 2), sE_enc (tr 2), tr_len]
    refine (selL_ok _ 0 2).trans ?_
    show enc (enc (evK (fE (enc (cE a) (cE b))) (cV x)) (enc (evK (sE (enc (cE a) (cE b))) (cV x)) (enc mkK (cKs ks))))
      (cVs vs) = _
    rw [fE_enc (cE a) (cE b), sE_enc (cE a) (cE b)]
    rfl
  | .hd e => by
    show evQ (enc (enc (tr 3) (cE e)) (cV x)) (cKs ks) (cVs vs) = _
    unfold evQ
    rw [fE_enc (enc (tr 3) (cE e)) (cV x), sE_enc (enc (tr 3) (cE e)) (cV x), fE_enc (tr 3), sE_enc (tr 3), tr_len]
    exact selL_ok _ 0 3
  | .tl e => by
    show evQ (enc (enc (tr 4) (cE e)) (cV x)) (cKs ks) (cVs vs) = _
    unfold evQ
    rw [fE_enc (enc (tr 4) (cE e)) (cV x), sE_enc (enc (tr 4) (cE e)) (cV x), fE_enc (tr 4), sE_enc (tr 4), tr_len]
    exact selL_ok _ 0 4
  | .ifn c t f => by
    show evQ (enc (enc (tr 5) (enc (cE c) (enc (cE t) (cE f)))) (cV x)) (cKs ks) (cVs vs) = _
    unfold evQ
    rw [fE_enc (enc (tr 5) (enc (cE c) (enc (cE t) (cE f)))) (cV x),
      sE_enc (enc (tr 5) (enc (cE c) (enc (cE t) (cE f)))) (cV x), fE_enc (tr 5), sE_enc (tr 5), tr_len]
    refine (selL_ok _ 0 5).trans ?_
    show enc (enc (evK (fE (enc (cE c) (enc (cE t) (cE f)))) (cV x))
      (enc (brK (fE (sE (enc (cE c) (enc (cE t) (cE f))))) (sE (sE (enc (cE c) (enc (cE t) (cE f))))) (cV x))
        (cKs ks))) (cVs vs) = _
    rw [fE_enc (cE c), sE_enc (cE c), fE_enc (cE t), sE_enc (cE t)]
    rfl
  | .call i e => by
    show evQ (enc (enc (tr 6) (enc (tr i) (cE e))) (cV x)) (cKs ks) (cVs vs) = _
    unfold evQ
    rw [fE_enc (enc (tr 6) (enc (tr i) (cE e))) (cV x), sE_enc (enc (tr 6) (enc (tr i) (cE e))) (cV x),
      fE_enc (tr 6), sE_enc (tr 6), tr_len]
    refine (selL_ok _ 0 6).trans ?_
    show enc (enc (evK (sE (enc (tr i) (cE e))) (cV x)) (enc (clK (fE (enc (tr i) (cE e)))) (cKs ks))) (cVs vs) = _
    rw [fE_enc (tr i), sE_enc (tr i)]
    rfl

theorem mkP_ok (ks : List K) : forall vs : List V, mkP (cKs ks) (cVs vs) (cS (.mk :: ks, vs)) = cS (mstep P (.mk :: ks, vs))
  | [] => sel_le _ _ _ 0 (Nat.le_refl 0)
  | [b] => by
    show mkP (cKs ks) (enc (cV b) NIL) (cS (.mk :: ks, [b])) = cS (.mk :: ks, [b])
    unfold mkP
    rw [fE_enc (cV b) NIL, sE_enc (cV b) NIL, sel_gt _ _ _ 0 (cV_pos b)]
    exact sel_le _ _ _ 0 (Nat.le_refl 0)
  | b :: a :: vs => by
    show mkP (cKs ks) (enc (cV b) (enc (cV a) (cVs vs))) (cS (.mk :: ks, b :: a :: vs)) =
      enc (cKs ks) (enc (enc (cV a) (cV b)) (cVs vs))
    unfold mkP
    rw [fE_enc (cV b), sE_enc (cV b), fE_enc (cV a), sE_enc (cV a), sel_gt _ _ _ 0 (cV_pos b),
      sel_gt _ _ _ 0 (cV_pos a)]

theorem ahP_ok (ks : List K) : forall vs : List V, ahP (cKs ks) (cVs vs) (cS (.ah :: ks, vs)) = cS (mstep P (.ah :: ks, vs))
  | [] => sel_le _ _ _ 0 (Nat.le_refl 0)
  | v :: vs => by
    show ahP (cKs ks) (enc (cV v) (cVs vs)) (cS (.ah :: ks, v :: vs)) = enc (cKs ks) (enc (cV (hdV v)) (cVs vs))
    unfold ahP
    rw [fE_enc (cV v), sE_enc (cV v), sel_gt _ _ _ 0 (cV_pos v), hdC_ok]

theorem atP_ok (ks : List K) : forall vs : List V, atP (cKs ks) (cVs vs) (cS (.at :: ks, vs)) = cS (mstep P (.at :: ks, vs))
  | [] => sel_le _ _ _ 0 (Nat.le_refl 0)
  | v :: vs => by
    show atP (cKs ks) (enc (cV v) (cVs vs)) (cS (.at :: ks, v :: vs)) = enc (cKs ks) (enc (cV (tlV v)) (cVs vs))
    unfold atP
    rw [fE_enc (cV v), sE_enc (cV v), sel_gt _ _ _ 0 (cV_pos v), tlC_ok]

theorem brP_ok (t f : E) (x : V) (ks : List K) : forall vs : List V,
    brP (enc (cE t) (enc (cE f) (cV x))) (cKs ks) (cVs vs) (cS (.br t f x :: ks, vs)) = cS (mstep P (.br t f x :: ks, vs))
  | [] => sel_le _ _ _ 0 (Nat.le_refl 0)
  | .nil :: vs => by
    show brP (enc (cE t) (enc (cE f) (cV x))) (cKs ks) (enc NIL (cVs vs)) (cS (.br t f x :: ks, .nil :: vs)) =
      enc (enc (evK (cE t) (cV x)) (cKs ks)) (cVs vs)
    unfold brP
    rw [fE_enc (cE t), sE_enc (cE t), fE_enc (cE f), sE_enc (cE f), fE_enc NIL, sE_enc NIL, sel_gt _ _ _ 0 nil_pos]
    exact sel_le _ _ _ 0 (Nat.le_refl 0)
  | .cons a b :: vs => by
    show brP (enc (cE t) (enc (cE f) (cV x))) (cKs ks) (enc (enc (cV a) (cV b)) (cVs vs))
        (cS (.br t f x :: ks, .cons a b :: vs)) = enc (enc (evK (cE f) (cV x)) (cKs ks)) (cVs vs)
    unfold brP
    rw [fE_enc (cE t), sE_enc (cE t), fE_enc (cE f), sE_enc (cE f), fE_enc (enc (cV a) (cV b)),
      sE_enc (enc (cV a) (cV b)), fE_enc (cV a), sel_gt _ _ _ 0 (enc_pos (cV a) (cV b)), sel_gt _ _ _ 0 (cV_pos a)]

theorem clP_ok (i : Nat) (ks : List K) : forall vs : List V,
    clP P (tr i) (cKs ks) (cVs vs) (cS (.cl i :: ks, vs)) = cS (mstep P (.cl i :: ks, vs))
  | [] => sel_le _ _ _ 0 (Nat.le_refl 0)
  | v :: vs => by
    show clP P (tr i) (cKs ks) (enc (cV v) (cVs vs)) (cS (.cl i :: ks, v :: vs)) =
      enc (enc (evK (cE (nthE P i)) (cV v)) (cKs ks)) (cVs vs)
    unfold clP
    rw [fE_enc (cV v), sE_enc (cV v), sel_gt _ _ _ 0 (cV_pos v), tr_len, show nthS P 0 i = cE (nthE P i) from nthS_ok P 0 i]

theorem frP_ok (ks : List K) (vs : List V) :
    forall k : K, frP P (cK k) (cKs ks) (cVs vs) (cS (k :: ks, vs)) = cS (mstep P (k :: ks, vs))
  | .ev e x => by
    show frP P (evK (cE e) (cV x)) (cKs ks) (cVs vs) (cS (.ev e x :: ks, vs)) = _
    unfold frP evK
    rw [fE_enc (tr 0), sE_enc (tr 0), tr_len]
    exact (selL_ok _ 0 0).trans (evQ_ok P x ks vs e)
  | .mk => by
    show frP P mkK (cKs ks) (cVs vs) (cS (.mk :: ks, vs)) = _
    unfold frP mkK
    rw [fE_enc (tr 1), tr_len]
    exact (selL_ok _ 0 1).trans (mkP_ok P ks vs)
  | .ah => by
    show frP P ahK (cKs ks) (cVs vs) (cS (.ah :: ks, vs)) = _
    unfold frP ahK
    rw [fE_enc (tr 2), tr_len]
    exact (selL_ok _ 0 2).trans (ahP_ok P ks vs)
  | .at => by
    show frP P atK (cKs ks) (cVs vs) (cS (.at :: ks, vs)) = _
    unfold frP atK
    rw [fE_enc (tr 3), tr_len]
    exact (selL_ok _ 0 3).trans (atP_ok P ks vs)
  | .br t f x => by
    show frP P (brK (cE t) (cE f) (cV x)) (cKs ks) (cVs vs) (cS (.br t f x :: ks, vs)) = _
    unfold frP brK
    rw [fE_enc (tr 4), sE_enc (tr 4), tr_len]
    exact (selL_ok _ 0 4).trans (brP_ok P t f x ks vs)
  | .cl i => by
    show frP P (clK (tr i)) (cKs ks) (cVs vs) (cS (.cl i :: ks, vs)) = _
    unfold frP clK
    rw [fE_enc (tr 5), sE_enc (tr 5), tr_len]
    exact (selL_ok _ 0 5).trans (clP_ok P i ks vs)

/-- **The code step follows the machine step.** -/
theorem stepC_ok : forall s : St, stepC P (cS s) = cS (mstep P s)
  | ([], vs) => by
    show stP P (enc NIL (cVs vs)) = enc NIL (cVs vs)
    unfold stP
    rw [fE_enc NIL]
    exact sel_le _ _ _ 0 (Nat.le_refl 0)
  | (k :: ks, vs) => by
    show stP P (enc (enc (cK k) (cKs ks)) (cVs vs)) = cS (mstep P (k :: ks, vs))
    unfold stP
    rw [fE_enc (enc (cK k) (cKs ks)), sE_enc (enc (cK k) (cKs ks)), fE_enc (cK k), sE_enc (cK k),
      sel_gt _ _ _ 0 (cK_pos k)]
    exact frP_ok P ks vs k

end

end Found.Pnp2965

#print axioms Found.Pnp2965.e_ij
#print axioms Found.Pnp2965.e_ij2
#print axioms Found.Pnp2965.lt_ij
#print axioms Found.Pnp2965.le_0j
#print axioms Found.Pnp2965.nthS_ok
#print axioms Found.Pnp2965.selL_ok
#print axioms Found.Pnp2965.enc_pos
#print axioms Found.Pnp2965.nil_pos
#print axioms Found.Pnp2965.cV_pos
#print axioms Found.Pnp2965.cK_pos
#print axioms Found.Pnp2965.hdC_ok
#print axioms Found.Pnp2965.tlC_ok
#print axioms Found.Pnp2965.evQ_ok
#print axioms Found.Pnp2965.mkP_ok
#print axioms Found.Pnp2965.ahP_ok
#print axioms Found.Pnp2965.atP_ok
#print axioms Found.Pnp2965.brP_ok
#print axioms Found.Pnp2965.clP_ok
#print axioms Found.Pnp2965.frP_ok
#print axioms Found.Pnp2965.stepC_ok
