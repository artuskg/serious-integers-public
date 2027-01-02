import OAI.NumberTheory.ABC.Vanishing.Target
import OAI.NumberTheory.ABC.Count.Main

namespace ConsumerCheck

theorem applyBound (bad : OAI.NumberTheory.ABC.Zero.BadBound) :
    OAI.NumberTheory.ABC.Vanishing.TargetLemma :=
  OAI.NumberTheory.ABC.Vanishing.target_of_aux_bad OAI.NumberTheory.ABC.Count.auxBound bad

#check @OAI.NumberTheory.ABC.Vanishing.target_of_aux_bad
#check @OAI.NumberTheory.ABC.Count.auxBound
#check @ConsumerCheck.applyBound
#print ConsumerCheck.applyBound
#print axioms ConsumerCheck.applyBound
set_option pp.funBinderTypes true
set_option pp.fullNames true
#print OAI.NumberTheory.ABC.Zero.BadBound

end ConsumerCheck
