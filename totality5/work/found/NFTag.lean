/-
  T106 (b), slice N4d(ix). found/NFTag — level-tagged f-maps: the f-map of
  level α (found/NFReduce) paired with the code of α in μ.  Tagged f-maps of
  different levels have disjoint images and stay injective up to equality,
  which is the hypothesis of freedom of action (found/NFAssemble); the
  tagged lift is again bottom-independent (found/NFLiftBI).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFReduce
import found.NFLiftBI

namespace Found

namespace NFTg

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU NFC NFD NFR NFLi NFAs NFLB

variable (K : Classical') {P : ParamsO} {e : Nat → P.μ} (he : Inj e)

/-- tag a code with its level -/
def tag (α : P.Λ) (x : P.μ) : P.μ := pair K P he (lamCode K P α, x)

theorem tag_level (α β : P.Λ) (x y : P.μ) (h : tag K he α x = tag K he β y) : α = β :=
  lamCode_inj K P _ _ (congrArg Prod.fst (pair_inj K P he _ _ h))

theorem tag_inj (α : P.Λ) (x y : P.μ) (h : tag K he α x = tag K he α y) : x = y :=
  congrArg Prod.snd (pair_inj K P he _ _ h)

variable {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β) (Ty : ∀ γ (h : P.ltΛ γ α), Typed (L γ h))
  (hB : Bound K L Ty)

/-- the tagged next level -/
def liftT : Lower P α :=
  lift K L Ty (fun X => tag K he α (fmap K he L Ty hB X))
    (fun X Y eq => congrArg (tag K he α) (fmap_resp K he L Ty hB X Y eq))

theorem liftT_inj (X Y : (liftT K he L Ty hB).T) (h : (liftT K he L Ty hB).fuzz X = (liftT K he L Ty hB).fuzz Y) :
    (liftT K he L Ty hB).eqv X Y :=
  fmap_inj K he L Ty hB X Y (tag_inj K he α _ _ h)

theorem liftT_botIndep : BotIndep (liftT K he L Ty hB) :=
  lift_botIndep K L Ty _ _

end NFTg

end Found

#print axioms Found.NFTg.tag_level
#print axioms Found.NFTg.tag_inj
#print axioms Found.NFTg.liftT
#print axioms Found.NFTg.liftT_inj
#print axioms Found.NFTg.liftT_botIndep
