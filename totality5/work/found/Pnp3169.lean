/-
  T330 piece 3169. found/Pnp3169 -- chain 3, step C3-7 s4 (TLA9f-16v, route R2): the entry and length bounds of the
  remainder fold. Every entry of d zeros mod q+1, of a vector reduced mod q+1 and of the place-0 addition mod q+1 is at
  most q (allB_zerosN, allB_mapMd, allB_addC0), so every entry of remF q ng d l is at most q (allB_remF). The fold
  keeps the length: d zeros have length d, x a mod (p, g) has length at most max(|a|, 1) and the place-0 addition keeps
  the length (len_zerosN, len_xmulS, len_addC0), so for 1 <= d every remainder fold has length at most d (len_remF).
    * allB_zerosN, allB_mapMd, allB_addC0, allB_xmulS, allB_remF, len_zerosN, len_mapMd, len_addC0, len_xmulS, len_remF.
  CIC dependence: none.
-/
import found.Pnp3167
import found.Pnp3124
namespace Found.Pnp3169
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (zipS)
open Found.Pnp3005 (allB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3059 (initS xmulS)
open Found.Pnp3116 (zerosN)
open Found.Pnp3120 (addC0 remF)
open Found.Pnp3167 (len_zipS)
open LibMod (md md_lt pos)

theorem allB_zerosN (q : Nat) : forall d : Nat, allB q (zerosN q d)
  | 0 => True.intro
  | d + 1 => ⟨Nat.le_of_lt_succ (md_lt (pos (k := q)) 0), allB_zerosN q d⟩

theorem allB_mapMd (q : Nat) : forall l : List Nat, allB q (mapMd (q + 1) l)
  | [] => True.intro
  | x :: l => ⟨Nat.le_of_lt_succ (md_lt (pos (k := q)) x), allB_mapMd q l⟩

theorem allB_addC0 (q c : Nat) : forall l : List Nat, allB q l -> allB q (addC0 (q + 1) c l)
  | [], _ => True.intro
  | _ :: _, h => ⟨Nat.le_of_lt_succ (md_lt (pos (k := q)) _), h.2⟩

theorem allB_xmulS (q : Nat) (ng a : List Nat) : allB q (xmulS (q + 1) ng a) := allB_mapMd q _

theorem allB_remF (q : Nat) (ng : List Nat) (d : Nat) : forall l : List Nat, allB q (remF q ng d l)
  | [] => allB_zerosN q d
  | c :: _ => allB_addC0 q c _ (allB_xmulS q ng _)

theorem len_zerosN (q : Nat) : forall d : Nat, (zerosN q d).length = d
  | 0 => rfl
  | d + 1 => congrArg Nat.succ (len_zerosN q d)

theorem len_mapMd (p : Nat) : forall l : List Nat, (mapMd p l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapMd p l)

theorem len_addC0 (p c : Nat) : forall l : List Nat, (addC0 p c l).length = l.length
  | [] => rfl
  | _ :: _ => rfl

theorem len_xmulS (p : Nat) (ng a : List Nat) (d : Nat) (h1 : 1 <= d) (ha : a.length <= d) : (xmulS p ng a).length <= d := by
  show (mapMd p (zipS (0 :: initS a) _)).length <= d
  rw [len_mapMd]
  refine Nat.le_trans (len_zipS _ _) ?_
  show Nat.succ (Found.Pnp2989.revS (lcase [] (fun _ tl => tl) (Found.Pnp2989.revS a))).length <= d
  rw [Found.Pnp3005.len_revS]
  have e := Found.Pnp3005.len_revS a
  revert e
  generalize Found.Pnp2989.revS a = u
  cases u with
  | nil => exact fun _ => h1
  | cons y t => exact fun e => Nat.le_trans (Nat.le_of_eq e) ha

theorem len_remF (q : Nat) (ng : List Nat) (d : Nat) (h1 : 1 <= d) : forall l : List Nat, (remF q ng d l).length <= d
  | [] => Nat.le_of_eq (len_zerosN q d)
  | c :: l => Nat.le_trans (Nat.le_of_eq (len_addC0 (q + 1) c _)) (len_xmulS (q + 1) ng _ d h1 (len_remF q ng d h1 l))

end Found.Pnp3169

#print axioms Found.Pnp3169.allB_zerosN
#print axioms Found.Pnp3169.allB_mapMd
#print axioms Found.Pnp3169.allB_addC0
#print axioms Found.Pnp3169.allB_xmulS
#print axioms Found.Pnp3169.allB_remF
#print axioms Found.Pnp3169.len_zerosN
#print axioms Found.Pnp3169.len_mapMd
#print axioms Found.Pnp3169.len_addC0
#print axioms Found.Pnp3169.len_xmulS
#print axioms Found.Pnp3169.len_remF
