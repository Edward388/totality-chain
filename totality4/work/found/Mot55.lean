/-
  T333 piece Mot55. found/Mot55 -- determinants commute with ring maps (toward elimination:
  evaluating the coefficients of a resultant).

  A ring map phi from K to L preserves sums, products, negatives, 0 and 1 (RHom). Applying phi to
  every entry of a list of columns (mapC) commutes with dropping row 0 (shc_map) and with lists
  (map_app'), and phi commutes with the signs (-1)^k (sgn_map). So phi of the Laplace walk is the
  Laplace walk of the mapped columns (lapS_map), and phi (det K n cs) = det L n (mapC cs) for every
  size n (det_map).
    * RHom, mapCol, mapC; sgn_map, shc_map, lapS_map, det_map.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot54

namespace Found.Mot55

open DetChain (CRing)

structure RHom {R S : Type} (K : CRing R) (L : CRing S) where
  f : R -> S
  add : forall a b, f (K.add a b) = L.add (f a) (f b)
  mul : forall a b, f (K.mul a b) = L.mul (f a) (f b)
  neg : forall a, f (K.neg a) = L.neg (f a)
  zero : f K.zero = L.zero
  one : f K.one = L.one

section
variable {R S : Type} (K : CRing R) (L : CRing S) (phi : RHom K L)

def mapCol (c : Nat -> R) : Nat -> S := fun r => phi.f (c r)

def mapC (cs : List (Nat -> R)) : List (Nat -> S) := cs.map (mapCol K L phi)

theorem sgn_map : forall (k : Nat) (x : R), phi.f (DetN.sgn K k x) = DetN.sgn L k (phi.f x)
  | 0, _ => rfl
  | k + 1, x => by
    show phi.f (K.neg (DetN.sgn K k x)) = L.neg (DetN.sgn L k (phi.f x))
    rw [phi.neg, sgn_map k x]

theorem shc_map : forall cs : List (Nat -> R),
    mapC K L phi (cs.map (DetN.shc (R := R))) = (mapC K L phi cs).map (DetN.shc (R := S))
  | [] => rfl
  | _ :: cs => congrArg (List.cons _) (shc_map cs)

theorem lapS_map (n : Nat) (IH : forall cs : List (Nat -> R), phi.f (DetN.det K n cs) = DetN.det L n (mapC K L phi cs)) :
    forall (cs pre suf : List (Nat -> R)),
    phi.f (DetN.lapS K (DetN.det K n) pre cs suf) =
      DetN.lapS L (DetN.det L n) (mapC K L phi pre) (mapC K L phi cs) (mapC K L phi suf)
  | [], _, _ => phi.zero
  | c :: cs, pre, suf => by
    show phi.f (K.add (DetN.sgn K pre.length (K.mul (c 0) (DetN.det K n ((pre ++ (cs ++ suf)).map DetN.shc))))
        (DetN.lapS K (DetN.det K n) (pre ++ [c]) cs suf)) =
      L.add (DetN.sgn L (mapC K L phi pre).length (L.mul (phi.f (c 0))
          (DetN.det L n ((mapC K L phi pre ++ (mapC K L phi cs ++ mapC K L phi suf)).map DetN.shc))))
        (DetN.lapS L (DetN.det L n) (mapC K L phi pre ++ [mapCol K L phi c]) (mapC K L phi cs) (mapC K L phi suf))
    rw [phi.add, sgn_map, phi.mul, IH, lapS_map n IH cs (pre ++ [c]) suf, shc_map]
    unfold mapC
    rw [DetN.map_app', DetN.map_app', DetN.map_app', DetN.len_map',
      DetN.map_app' DetN.shc (List.map (mapCol K L phi) pre), DetN.map_app' (mapCol K L phi) pre [c]]
    rfl

theorem det_map : forall (n : Nat) (cs : List (Nat -> R)), phi.f (DetN.det K n cs) = DetN.det L n (mapC K L phi cs)
  | 0, _ => phi.one
  | n + 1, cs => lapS_map K L phi n (det_map n) cs [] []

end

end Found.Mot55

#print axioms Found.Mot55.sgn_map
#print axioms Found.Mot55.shc_map
#print axioms Found.Mot55.lapS_map
#print axioms Found.Mot55.det_map
