/-
  hodge/P1OctMap.lean — HODGE goal HC-T1c (second piece, definitions): the simplex maps of the octahedral
  triangulation of P^1 (complex hodge/P1Oct). On a simplex s with vertices s_0, …, s_d and affine coordinates t,
  the octahedron point has q = p1 + i p2 = qv(s_0) + Σ t_b (qv(s_{b+1}) − qv(s_0)) and m = |p1| + |p2| =
  mv(s_0) + Σ t_b (mv(s_{b+1}) − mv(s_0)) (m is affine on each face: 1 at the equator, 0 at the poles).
    upper simplices (no south pole):  σ = (1, q)                              chart [1 : w], w = q
    lower simplices (south pole 5):   σ = (2m·conj(q), 2|q|² + 2 − 2m)       chart [u : 1]
  On the equator (m = 1) the lower lift is 2·conj(q)·(1, q), the same line as the upper one. Both lifts are
  polynomial in t, with first coordinate 1 (upper) and second coordinate ≥ 1 (lower, hodge/P1OctPt). The derivatives are the
  exact partial derivatives of these polynomials. Sanity values at the vertices by rfl.
    octT, sig_v0, sig_v4, sig_v5
  Lean 4 core plus hodge/P1Oct.
-/
import hodge.P1Oct

namespace P1OctMap
open Open.HodgeF LibRat Open.RQ P1Oct

/-- q at the vertices: 1, i, −1, −i on the equator, 0 at the poles. -/
def qv : Nat → GQ
  | 0 => (oneQ, zeroQ)
  | 1 => (zeroQ, oneQ)
  | 2 => (negQ oneQ, zeroQ)
  | 3 => (zeroQ, negQ oneQ)
  | _ + 4 => (zeroQ, zeroQ)

/-- m at the vertices: 1 on the equator, 0 at the poles. -/
def mv : Nat → Q
  | 0 => oneQ
  | 1 => oneQ
  | 2 => oneQ
  | 3 => oneQ
  | _ + 4 => zeroQ

def gscale (c : Q) (a : GQ) : GQ := (mulQ c a.1, mulQ c a.2)

/-- a₀ + Σ t_b (a_{b+1} − a₀) over the Gaussian rationals. -/
def affG (a0 : GQ) : List GQ → List Q → GQ
  | [], _ => a0
  | _ :: _, [] => a0
  | a :: as, x :: t => gadd (gscale x (gsub a a0)) (affG a0 as t)

/-- a₀ + Σ t_b (a_{b+1} − a₀) over the rationals. -/
def affQ (a0 : Q) : List Q → List Q → Q
  | [], _ => a0
  | _ :: _, [] => a0
  | a :: as, x :: t => addQ (mulQ x (subQ a a0)) (affQ a0 as t)

def qOf (s : Simp) (t : List Q) : GQ := affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) t
def mOf (s : Simp) (t : List Q) : Q := affQ (mv (nthD s 0 0)) ((dropN 1 s).map mv) t

/-- ∂q/∂t_b and ∂m/∂t_b (constants on the simplex). -/
def dq (s : Simp) (b : Nat) : GQ := gsub (qv (nthD s (b + 1) 0)) (qv (nthD s 0 0))
def dm (s : Simp) (b : Nat) : Q := subQ (mv (nthD s (b + 1) 0)) (mv (nthD s 0 0))

def south : Simp → Bool
  | [] => false
  | v :: s => Nat.beq v 5 || south s

def cst (g : GQ) : CR := fun _ => g

def upL (q : GQ) (_m : Q) : List GQ := [(oneQ, zeroQ), q]
def loL (q : GQ) (m : Q) : List GQ :=
  [gscale (addQ m m) (gconj q), (subQ (addQ (addQ (gnorm2 q) (gnorm2 q)) (addQ oneQ oneQ)) (addQ m m), zeroQ)]

/-- Re(conj(q)·d). -/
def reDot (q d : GQ) : Q := addQ (mulQ q.1 d.1) (mulQ q.2 d.2)

def upD (_q d : GQ) (_m _e : Q) : List GQ := [(zeroQ, zeroQ), d]
def loD (q d : GQ) (m e : Q) : List GQ :=
  [gadd (gscale (addQ m m) (gconj d)) (gscale (addQ e e) (gconj q)),
    (subQ (addQ (addQ (reDot q d) (reDot q d)) (addQ (reDot q d) (reDot q d))) (addQ e e), zeroQ)]

def sigMap (s : Simp) (t : List Q) : CVec :=
  (cond (south s) (loL (qOf s t) (mOf s t)) (upL (qOf s t) (mOf s t))).map cst

def sigDer (s : Simp) (b : Nat) (t : List Q) : CVec :=
  (cond (south s) (loD (qOf s t) (dq s b) (mOf s t) (dm s b)) (upD (qOf s t) (dq s b) (mOf s t) (dm s b))).map cst

def octSig (s : Simp) : SSimplex := ⟨s.length - 1, sigMap s, sigDer s⟩

/-- **The octahedral triangulation datum of P^1.** -/
def octT : Triang := ⟨octK, 6, octSig⟩

/-- At vertex 0 (q = 1) the upper lift is (1, 1). -/
theorem sig_v0 : (sigMap [0] []).map (fun c => c 0) = [(oneQ, zeroQ), (oneQ, zeroQ)] := rfl

/-- At the north pole the lift is (1, 0). -/
theorem sig_v4 : (sigMap [4] []).map (fun c => c 0) = [(oneQ, zeroQ), (zeroQ, zeroQ)] := rfl

/-- At the south pole the lift is (0, 2). -/
theorem sig_v5 : (sigMap [5] []).map (fun c => c 0) = [(zeroQ, zeroQ), (qN 2, zeroQ)] := rfl

end P1OctMap

#print axioms P1OctMap.octT
#print axioms P1OctMap.sig_v0
#print axioms P1OctMap.sig_v4
#print axioms P1OctMap.sig_v5
