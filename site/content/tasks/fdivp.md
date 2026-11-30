IEEE 754 division for every binary format at once: the exponent width `W` and the precision `P` are
parameters, a value is $W + P$ bits, and the divider must be right for {{range}}
(binary16 is `(5, 11)`, bfloat16 `(8, 8)`, binary32 `(8, 24)`). Rounding is to nearest with ties to even,
subnormals are kept, and every NaN result is the format's canonical quiet NaN: the statement's function is
IEEE 754 division itself, `LeanModels.SoftFloat.Binary.divide` from Proglib's IEEE 754 library, which cites the
standard clause by clause. Exception flags are not part of the task.

Run-time `/ % **` are banned; `+ - *` and the comparisons are allowed. The score is taken at `(W, P) = (5, 11)`.
Par is the proved restoring divider, a word-level netlist with the normalizer and the restoring steps as generate
loops: {{fdivp.area}} and a {{fdivp.time}} critical path on sky130 ({{fdivp.ge}}, depth {{fdivp.depth}}),
{{fdivp.score}}. Each proof covers every format in that range and every pair of operands.
