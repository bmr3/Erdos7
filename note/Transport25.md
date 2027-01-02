# Transporte de tarifas y máximos por simetría

Cada `Action g` permuta filas, columnas y bloques de la forma determinada por el grupo de descuentos \(g\). Conserva la rama de cada fila, el conjunto activo, el índice de bloque inducido sobre cada celda activa y las masas en toda la cuadrícula. La matriz de masas por sí sola sería insuficiente para transportar las marcas si se cambiase de rama o se alterase la incidencia de los bloques.

## Identidades verificadas

- `Transport25.lean` demuestra la igualdad de precios ponderados para toda función de masa y carga. El transporte de la suma y del máximo de incrementos usa la biyección de celdas activas.
- `Maxima25.lean` aplica simultáneamente la permutación al vértice y a la marca primaria. En las ocho proyecciones, una coordenada fija sigue fija y las coordenadas libres se recorren por biyección. Cada máximo se toma sobre el conjunto transportado, antes de redondear. En `Action.common_eq` la marca común se mantiene durante la suma de las 108 capas. En `Action.independent_eq` se conserva la rama y se maximiza por separado dentro de cada capa.
- `Refined25.lean` mantiene el lugar de la incidencia individual de \(45n\) durante la suma del segundo mayorante. El máximo sobre ese lugar se toma después de sumar. `Action.transport_bestPeak` permite utilizar tablas de tarifas más generales si los precios ponderados coinciden bajo la permutación en las celdas activas. `common_le_independent` justifica el paso desde un presupuesto independiente a una cota del importe común.
- `Pointwise25.lean` verifica el límite uniforme de 140 para las cargas que se leen al calcular ambos mayorantes. Dos tablas que coincidan en las celdas activas y en las cargas desde 0 hasta 140 producen los mismos resultados, aunque sus valores fuera de ese intervalo difieran.
- `PackedTransport25.lean` da la especialización a las 39 tarifas empaquetadas. Las hipótesis de `agree_packed` tienen la forma de los lemas `scaled_eq` y `price_eq` del proyecto. `Action.packed_peaks` identifica los máximos completos a partir de esa igualdad finita de tarifas.

La demostración de transporte no necesita minimalidad del representante elegido, ni supone que todos los presupuestos en una órbita coinciden. Para transportar un pago a un vértice basta una acción que lo envíe al representante certificado y un presupuesto testigo a lo sumo igual al suyo.

## Dependencias

La compilación aislada importa `EnvelopeDefs23`, las tarifas de `PriceData21` y definiciones copiadas del proyecto para `SymmetryDefs25.lean`. Se puede generar esa última fuente mediante `python3 symmetry_defs25.py ruta/al/proyecto/Lean`. Se usaron los cuerpos de `Jensen15`, `Inc16`, `Choices16`, `Layer16` y `Weighted16`. La correspondencia de los sumandos numéricos con los máximos sigue siendo una obligación distinta de la invariancia por permutaciones.

## Descomposición del borde

`Boundary25.lean` usa las fórmulas de 32 clases de `GroupJoint24` y sus dependencias para las doce capas con \(v=0\). El lema `singleEdge_eq` aplica la identidad de redondeo independiente de `layer32`. El lema `jointEdge_eq` aplica `candidate32` a la marca fija y al máximo de su fibra de filas. Para \(v=0\) desaparecen las contribuciones que llevan un factor \(v\). Las dos proyecciones que permanecen son la marca completa y la fibra con columna y bloque fijos.

- `independent_parts` separa la esquina, once capas de columna y una última suma de las 96 capas con \(v>0\).
- `common_parts` separa la esquina, las ocho capas de fila, las once capas de columna y las 88 capas interiores. Conserva la marca y la rama en los cuatro sumandos.

## Correspondencia con las listas empaquetadas

`PartOrigins25.lean` importa `Boundary25` y `Pay25`. Su definición `piece xs j k` lee el dígito de índice \(j\) de la palabra limpia en la posición \(k\). Los lemas `bill_range`, `thirteen_terms` y `four_terms` demuestran cómo se recupera `bill` en el orden de `emit24.py`.

Para `SplitPieces`, los índices de palabra de 0 a 11 corresponden a \(u=0,\ldots,11\) con \(v=0\). El índice 12 corresponde a las otras 96 capas. Para `JointPieces`, los índices 0, 1, 2 y 3 corresponden a la esquina, las filas, las columnas y el interior de `common24.cpp`. El dígito se identifica en este caso mediante `quadIndex q`.

`origins_from_pieces` transforma las cotas de cada palabra en las dos cotas de `Origins` para tablas certificadas. `initial_from_pieces` incorpora la cobertura y el transporte de órbitas para obtener `InitialBills`. Ambos resultados requieren la hipótesis geométrica `LocalPieces`. Las pruebas de suma y transporte por sí solas no verifican las cotas de cada palabra.
