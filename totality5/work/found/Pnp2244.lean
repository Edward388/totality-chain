/-
  T330 piece 2244. found/Pnp2244 -- nested-list multivariate polynomials have bounded degree in every
  coordinate, also after substituting multilinear functions (gap reduction, window 5 side: the low-degree
  polynomial P that the line test of window 4 attaches to the proof oracle).

  MP, evH, evM, allD, DegLe are the definitions of window 4 (lib/acc/AccMultiLine), copied: a polynomial in
  k + 1 variables is the list of its coefficients in the first variable, each a polynomial in k variables.
  DegLe d k P bounds the coefficient count by d + 1 at every level. per_evM: then evM k P has degree at most
  d in every coordinate (PerVar). per_evH and per_compM: substituting for the k variables functions of m
  variables of degree at most 1 in every coordinate gives degree at most k (d + 1) in every coordinate.
    * MP, evH, evM, allD, DegLe, ev_evH, per_lin, len_map', allD_imp, per_evM, per_evH, per_compM.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2243

namespace Found.Pnp2244

set_option autoImplicit false

open DetChain
open LibPoly (ev)
open Found.Pnp2233 (PolyIn PerVar)
open Found.Pnp2234 (AllP per_const per_add per_mul per_mono per_congr)

/-- Multivariate polynomials as nested coefficient lists (window 4, AccMultiLine). -/
def MP (R : Type) : Nat -> Type
  | 0 => R
  | k + 1 => List (MP R k)

variable {R : Type} (K : CRing R)

def evH {X : Type} (g : X -> R) (x0 : R) : List X -> R
  | [] => K.zero
  | c :: cs => K.add (g c) (K.mul x0 (evH g x0 cs))

def evM : (k : Nat) -> MP R k -> List R -> R
  | 0, c, _ => c
  | k + 1, cs, x => evH K (fun c => evM k c x.tail) (x.headD K.zero) cs

def allD {X : Type} (P : X -> Prop) : List X -> Prop
  | [] => True
  | c :: cs => P c /\ allD P cs

def DegLe (d : Nat) : (k : Nat) -> MP R k -> Prop
  | 0, _ => True
  | k + 1, cs => List.length (α := MP R k) cs <= d + 1 /\ allD (DegLe d k) cs

theorem ev_evH {X : Type} (g : X -> R) (x0 : R) : forall cs : List X, evH K g x0 cs = ev K (cs.map g) x0
  | [] => rfl
  | c :: cs => by
    show K.add (g c) (K.mul x0 (evH K g x0 cs)) = K.add (g c) (K.mul x0 (ev K (cs.map g) x0))
    rw [ev_evH g x0 cs]

theorem per_lin {X : Type} (d m : Nat) (G : X -> List R -> R) (r : R) :
    forall cs : List X, allD (fun c => PerVar K d m (G c)) cs -> PerVar K d m (fun xs => evH K (fun c => G c xs) r cs)
  | [], _ => per_const K d K.zero m
  | c :: cs, h => by
    have a := per_mul K 0 d m (fun _ => r) _ (per_const K 0 r m) (per_lin d m G r cs h.2)
    rw [Nat.zero_add] at a
    exact per_add K d m _ _ h.1 a

theorem len_map' {α β : Type} (f : α -> β) : forall l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

theorem allD_imp {X : Type} (P Q : X -> Prop) (f : forall c, P c -> Q c) : forall cs : List X, allD P cs -> allD Q cs
  | [], _ => True.intro
  | c :: cs, h => And.intro (f c h.1) (allD_imp P Q f cs h.2)

theorem per_evM (d : Nat) : forall (k : Nat) (P : MP R k), DegLe d k P -> PerVar K d k (evM K k P)
  | 0, _, _ => True.intro
  | k + 1, cs, h => by
    have h1 : List.length (α := MP R k) cs <= d + 1 := h.1
    have h2 : allD (DegLe d k) (cs : List (MP R k)) := h.2
    exact And.intro
      (fun xs => Exists.intro (List.map (fun c => evM K k c xs) (cs : List (MP R k)))
        (And.intro (by rw [len_map' (fun c => evM K k c xs) (cs : List (MP R k))]; exact h1)
          (fun X => (ev_evH K (fun c => evM K k c xs) X (cs : List (MP R k))).symm)))
      (fun r => per_lin K d k (fun c => evM K k c) r (cs : List (MP R k))
        (allD_imp _ _ (fun c hc => per_evM d k c hc) _ h2))

theorem per_evH {X : Type} (E m : Nat) (G : X -> List R -> R) (x0 : List R -> R) (h0 : PerVar K 1 m x0) :
    forall cs : List X, allD (fun c => PerVar K E m (G c)) cs ->
      PerVar K (cs.length + E) m (fun x => evH K (fun c => G c x) (x0 x) cs)
  | [], _ => per_const K _ K.zero m
  | c :: cs, h => by
    have a := per_mul K 1 (cs.length + E) m _ _ h0 (per_evH E m G x0 h0 cs h.2)
    have e : 1 + (cs.length + E) = cs.length + 1 + E := by rw [Nat.add_comm 1, Nat.add_right_comm]
    rw [e] at a
    exact per_add K _ m _ _ (per_mono K E _ (Nat.le_add_left E _) m _ h.1) a

theorem per_compM (d m : Nat) : forall (k : Nat) (P : MP R k) (gs : List (List R -> R)), DegLe d k P ->
    AllP (PerVar K 1 m) gs -> gs.length = k -> PerVar K (k * (d + 1)) m (fun x => evM K k P (gs.map (fun g => g x)))
  | 0, _, _, _, _, _ => by rw [Nat.zero_mul]; exact per_const K 0 _ m
  | k + 1, cs, g :: gs, h, hg, hl => by
    have h1 : List.length (α := MP R k) cs <= d + 1 := h.1
    have h2 : allD (DegLe d k) (cs : List (MP R k)) := h.2
    have a := per_evH K (k * (d + 1)) m (fun (c : MP R k) x => evM K k c (gs.map (fun g => g x))) g hg.1 (cs : List (MP R k))
      (allD_imp _ _ (fun c hc => per_compM d m k c gs hc hg.2 (Nat.succ.inj hl)) _ h2)
    have le : List.length (α := MP R k) cs + k * (d + 1) <= (k + 1) * (d + 1) := by
      rw [Nat.succ_mul, Nat.add_comm (k * (d + 1))]
      exact Nat.add_le_add_right h1 _
    exact per_mono K _ _ le m _ a
  | _ + 1, _, [], _, _, hl => Nat.noConfusion hl

end Found.Pnp2244

#print axioms Found.Pnp2244.MP
#print axioms Found.Pnp2244.evH
#print axioms Found.Pnp2244.evM
#print axioms Found.Pnp2244.allD
#print axioms Found.Pnp2244.DegLe
#print axioms Found.Pnp2244.ev_evH
#print axioms Found.Pnp2244.per_lin
#print axioms Found.Pnp2244.len_map'
#print axioms Found.Pnp2244.allD_imp
#print axioms Found.Pnp2244.per_evM
#print axioms Found.Pnp2244.per_evH
#print axioms Found.Pnp2244.per_compM
