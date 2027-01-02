# Esquina común y reducción de las marcas de la revisión 26

El dominio son las 2.808 entradas de `CommonData`, con 280 marcas cada una. El índice de la marca incluye la rama. Se usan las mismas tablas, numeradores y techos que en la revisión 25.

## Comprobación de la esquina

En la capa de índices cero los coeficientes de las proyecciones que liberan algún eje son nulos. Sólo queda el candidato en la propia marca. La carga previa de cada celda activa es 1 más el número de coincidencias de rama, fila, columna y bloque con la marca. Para cada posición de celda y cada rama del bloque borrado se tabulan cinco palabras binarias. El campo de índice j de la palabra n es uno si la carga previa para la marca j es n. `Mask26.lean` verifica directamente en el kernel las 56.000 lecturas de esos campos.

Cada palabra tiene 280 campos de 64 bits. La combinación lineal de las cinco máscaras con los precios ponderados de carga 1 hasta 5 da los pagos previos. Con los precios para cargas 2 hasta 6 se obtienen los pagos posteriores. Se verifica el límite de 40 bits para los seis pagos en toda celda. `Word26.lean` y `CornerProof26.lean` demuestran la lectura exacta de las sumas, los productos y las diferencias relevantes, sin préstamos entre campos.

Sea D la primera palabra de la tabla, con sus campos multiplicados por 120, y S la suma de pagos previos sobre las celdas. Se exige por campo que S no supere D. Si A y B son los pagos antes y después en una celda, se exige también que B no supere A más D menos S. El máximo de los incrementos de todas las celdas queda así acotado por D menos S. El techo de la suma dividida por 120 es a lo sumo el importe de la esquina. El teorema `CommonCorner26.all_corners` aplica este argumento a las **786.240 esquinas comunes** sin premisas de cotas independientes.

## Descarte con dos posiciones independientes

Las otras 107 capas se dividen en las 96 con profundidad vertical positiva y las once con profundidad vertical cero y profundidad horizontal positiva. En el primer conjunto los numeradores verticales son constantes y sólo importa la fila del vértice objetivo. En el segundo conjunto sólo importan su columna y bloque. La masa de cada celda es la del grupo y no depende del vértice.

Para cada entrada se buscan dos posiciones sin máscara de la misma tarifa y grupo. Una conserva la fila y la otra conserva columna y bloque. Cada posición proporciona el subtotal correspondiente para la rama de la marca, bajo la hipótesis `Splits IndependentData`. El comparador de la revisión 25 garantiza que cada capa común está acotada por la independiente para esa rama. Las cotas por posición pueden sumarse sin cambiar la marca original. El verificador comprueba que las dos posiciones y ambas ramas satisfacen los requisitos y que cada marca descartada queda pagada al añadir su esquina concreta a los dos subtotales.

En 18 entradas no se encontró una posición independiente para la columna. Se conservan las 280 marcas de cada una. Las otras 2.790 entradas tienen testigos para ambos subtotales y dejan 16.317 comparaciones pendientes. Las listas explícitas suman **21.357 trabajos** frente a 786.240, una reducción del 97,28 % en esta parte del cálculo si se prueban las cotas independientes.

- `CommonCorner26.outside_jobs` demuestra la desigualdad respecto del presupuesto testigo para las marcas fuera de la lista bajo las cotas independientes. No presupone que el importe común sin holgura domine la suma.
- `CommonCorner26.initial_sparse` usa las dos premisas `Splits IndependentData` y `Residual`. La segunda pide, para cada elemento de `outstanding`, que la suma de la esquina ya certificada y las tres partes geométricas restantes quepa en el presupuesto. Ambas premisas siguen abiertas. Esta reducción no certifica las familias de tarifas posteriores.

## Dieciocho excepciones con la columna enmascarada

Las 18 entradas corresponden a los grupos 1719 y 1775, siempre con índice de columna y bloque 27. Para cada uno de esos dos grupos y ambas ramas, `ShadowProof26.lean` y las tablas generadas verifican el máximo independiente sobre las 140 posiciones para las once capas de profundidad horizontal positiva y profundidad vertical cero. A esa profundidad horizontal, el multiplicador de la fila es constante. Cada comparación usa una palabra de 12 × 39 campos de 128 bits. La primera capa se omite en la aplicación del resultado. Se comprueban sólo las cotas requeridas en las tarifas seleccionadas. Las demás componentes de la palabra usan un límite amplio.

El teorema `CommonCorner26.caps_paid` certifica estas cotas sin hipótesis geométricas. Al sumarlas con la esquina y el subtotal de las 96 capas restantes de una posición independiente sin máscara, la comparación con el presupuesto deja 52 marcas de las 5.040 de este caso.

El teorema `CommonCorner26.remaining_count` verifica que la lista final tiene **16.369 elementos**. La lista se obtiene conservando las 16.317 marcas del primer caso y las 52 del segundo. `CommonCorner26.outside_remaining` da la cota para cada marca exterior a la lista, bajo el supuesto de las cotas independientes. Se eliminan así 769.871 comparaciones, el 97,92 % del total.

La entrada al paso siguiente es `CommonCorner26.initial_reduced`, en `Reduced26.lean`. Sus dos premisas son las cotas independientes `Splits IndependentData` y las desigualdades `Reduced` en los elementos de `remainingJobs`. El objetivo de cada elemento consiste en sumar al importe de la esquina los otros tres subtotales geométricos y comparar la suma con el presupuesto testigo. Las dos premisas permanecen abiertas en este módulo.

## Reproducción

Se necesitan Lean 4.28.0, Mathlib en rutas absolutas de LEAN_PATH y Python con NumPy. El primer argumento de `reproduce_common26.sh` es el directorio con los módulos iniciales de la revisión 25 y los de `independent26`, en particular `EdgeWide26` y `PanelProof26`. El segundo argumento opcional es un directorio de salida vacío donde conservar los objetos compilados.

~~~bash
GENERATE_ONLY=1 bash common26/reproduce_common26.sh
bash common26/reproduce_common26.sh "$initial" "$out_common"
~~~

La primera orden comprueba los hashes de las 17 fuentes generadas y no necesita los objetos compilados. Con `REPLAY=1` se repite además la verificación de cuatro módulos finales mediante leanchecker.
