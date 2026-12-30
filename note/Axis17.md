# Máximos espaciales empaquetados

[AxisPacked17.lean](../Lean/AxisPacked17.lean) calcula a la vez 140 máximos entre dos tablas. Cada entrada ocupa los 63 bits inferiores de un campo de 64 bits. El bit más alto queda libre para comparar dos valores. Si $x,y<2^{63}$, entonces

$$
d=2^{63}+x-y
$$

se encuentra entre 1 y $2^{64}-1$. El bit 63 de $d$ indica si $x\ge y$. El algoritmo extiende este bit en una máscara de 63 bits inferiores. Si se activa, los bits inferiores de $d$ contienen $x-y$. En caso contrario, la máscara anula esta diferencia. Sumar el resultado a $y$ da $\max(x,y)$.

El lema `slot_laneMax` demuestra la igualdad de esta operación con el máximo en cada campo, incluida la ausencia de acarreos. El lema `axisMax_le` aplica la operación a todas las copias de una fila, columna o bloque. Su composición `gridMax_le` equivale a la cota simultánea sobre todos los índices de $0$ a $139$.

[QuadMax17.lean](../Lean/QuadMax17.lean) utiliza una tabla por cada valor del primer dígito binario. `quadMax_le` demuestra que el resultado es el menor tope común de los 280 códigos. El lema `rawPeak_le_quadMax` lo aplica a las tablas de `rawShort` que se puedan certificar por exceso. El lema `rawPeak_eq_quadMax` da la igualdad si las tablas son exactas. Como en el [cálculo de mezclas](Mezclas17.md), se debe verificar por separado la relación de los datos de entrada con las sumas aritméticas de la prueba.
