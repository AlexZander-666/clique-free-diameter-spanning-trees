import Publication
set_option pp.fullNames true
#print Publication.General
#print Publication.Three
#print Publication.Classification
#print Publication.Compare
example : Publication.General := Publication.general
example : Publication.Three := Publication.three
example : Publication.Classification := Publication.classification
example : Publication.Compare := Publication.compare
#check @Publication.general
#check @Publication.three
#check @Publication.classification
#check @Publication.compare
#print axioms Publication.General
#print axioms Publication.Three
#print axioms Publication.Classification
#print axioms Publication.Compare
#print axioms Publication.general
#print axioms Publication.three
#print axioms Publication.classification
#print axioms Publication.compare
